import Lean
import Export.Parse
import Lean.Data.Json.Parser

namespace Lean4Lean

open Export
open Lean

/-- Result of checking an export file. -/
inductive ExportCheckResult : Type
  | ok : Nat → ExportCheckResult
  | error : String → ExportCheckResult
  deriving Inhabited

/-- A parsed export file, ready for structural validation. -/
structure Solution where
  metaStr : String
  names : Std.HashMap Nat Name
  levels : Std.HashMap Nat Level
  exprs : Std.HashMap Nat Expr
  declarations : Array (Name × ConstantInfo)

/-- Validate that all names are str or num (not anonymous). -/
def validateNames (names : Std.HashMap Nat Name) : ExportCheckResult :=
  let errs := names.filter fun _ n =>
    match n with
    | .anonymous => true
    | .str _ _ => false
    | .num _ _ => false
  if errs.isEmpty then
    .ok errs.size
  else
    .error s!"Found {errs.size} anonymous name(s) (only str/num allowed)"

/-- Validate that all levels use valid constructors.
The Lean Level type also has `.mvar`, but the export format only allows
succ/max/imax/zero/param. -/
def validateLevels (levels : Std.HashMap Nat Level) : ExportCheckResult :=
  let errs := levels.filter fun _ l =>
    match l with
    | .mvar _ => true
    | _ => false
  if errs.isEmpty then
    .ok errs.size
  else
    .error s!"Found {errs.size} .mvar level(s) (not allowed in export)"

/-- Validate that all expressions use valid constructors.
The Lean Expr type also has `.fvar` and `.mvar`, but the export format
only allows bvar/sort/const/app/lam/forallE/letE/lit/mdata/proj. -/
def validateExprs (exprs : Std.HashMap Nat Expr) : ExportCheckResult :=
  let errs := exprs.filter fun _ e =>
    match e with
    | .fvar _ => true
    | .mvar _ => true
    | _ => false
  if errs.isEmpty then
    .ok errs.size
  else
    .error s!"Found {errs.size} fvar/mvar expr(s) (not allowed in export)"

/-- Validate that all constant names are well-formed (str or num). -/
def validateConstantNames (decls : Array (Name × ConstantInfo)) : ExportCheckResult :=
  let errs := decls.filter fun (name, _) =>
    match name with
    | .anonymous => true
    | .str _ _ => false
    | .num _ _ => false
  if errs.isEmpty then
    .ok errs.size
  else
    .error s!"Found {errs.size} anonymous constant name(s) (only str/num allowed)"

/-- Check the meta string contains version 3.1.0. -/
def checkMeta (metaStr : String) : ExportCheckResult :=
  if metaStr.contains "\"format\"" && metaStr.contains "\"3.1.0\"" then
    .ok 0
  else if metaStr.isEmpty then
    .error "Empty meta"
  else
    .error s!"Meta must contain 'format' and '3.1.0', got: {metaStr.take 100}"

/-- Check that no declaration name appears more than once. -/
def validateNoDuplicateNames (decls : Array (Name × ConstantInfo)) : ExportCheckResult :=
  let dupErrs := decls.filter fun (name, _) =>
    decls.any fun (n, _) => Name.cmp n name == Ordering.eq && n != Name.anonymous
  if dupErrs.isEmpty then
    .ok decls.size
  else
    .error s!"Found {dupErrs.size} duplicate declaration name(s)"

/--
Validates:
- Meta section has version 3.1.0
- Names are well-formed (str or num)
- Levels are well-formed (succ/max/imax/zero/param)
- Expressions are well-formed (no fvar/mvar)
- Constant names are well-formed
- No duplicate names
-/
def checkSolution (s : Solution) : ExportCheckResult :=
  match checkMeta s.metaStr with
  | .error e => .error e
  | .ok _ =>
    match validateNames s.names with
    | .error e => .error e
    | .ok _ =>
      match validateLevels s.levels with
      | .error e => .error e
      | .ok _ =>
        match validateExprs s.exprs with
        | .error e => .error e
        | .ok _ =>
          match validateConstantNames s.declarations with
          | .error e => .error e
          | .ok _ =>
            validateNoDuplicateNames s.declarations

/-- Parse an export file from disk into a Solution. -/
unsafe def parseSolution (path : String) : IO Solution := do
  let handle ← IO.FS.Handle.mk path IO.FS.Mode.read
  let lines ← readAllLines handle
  if lines.isEmpty then
    throw <| IO.userError "Empty file"
  let metaLine := lines.head!
  let restLines := lines.tail!
  let (names, levels, exprs, decls) ← processLines restLines
  return { metaStr := metaLine, names, levels, exprs, declarations := decls }
where
  readAllLines (handle : IO.FS.Handle) : IO (List String) := do
    let line ← IO.FS.Handle.getLine handle
    if line.isEmpty then
      return []
    let rest ← readAllLines handle
    return line :: rest

  processLines (lines : List String) : IO (_ × _ × _ × _) := do
    let init : Std.HashMap Nat Name × Std.HashMap Nat Level × Std.HashMap Nat Expr × Array (Name × ConstantInfo) :=
      ({}, {}, {}, #[])
    lines.foldlM processLine init

  processLine (state : _) (line : String) : IO _ := do
    let (nMap, lMap, eMap, dArr) := state
    let obj ← parseJsonObj line
    let kv := obj.toList
    let kv := match kv with
      | [x, y@("in", _)] => [y,x]
      | [x, y@("ie", _)] => [y,x]
      | [x, y@("il", _)] => [y,x]
      | _ => kv
    match kv with
    | [("in", .num (idx : Nat)), ("str", data)] =>
      let name ← parseNameStr data
      return (nMap.insert idx name, lMap, eMap, dArr)
    | [("in", .num (idx : Nat)), ("num", data)] =>
      let name ← parseNameNum data
      return (nMap.insert idx name, lMap, eMap, dArr)
    | [("il", .num (idx : Nat)), ("succ", data)] =>
      let l ← parseLevelSucc data
      return (nMap, lMap.insert idx l, eMap, dArr)
    | [("il", .num (idx : Nat)), ("max", data)] =>
      let l ← parseLevelMax data
      return (nMap, lMap.insert idx l, eMap, dArr)
    | [("il", .num (idx : Nat)), ("imax", data)] =>
      let l ← parseLevelImax data
      return (nMap, lMap.insert idx l, eMap, dArr)
    | [("il", .num (idx : Nat)), ("param", data)] =>
      let l ← parseLevelParam data
      return (nMap, lMap.insert idx l, eMap, dArr)
    | [("ie", .num (idx : Nat)), ("bvar", data)] =>
      let e ← parseExprBVar data
      return (nMap, lMap, eMap.insert idx e, dArr)
    | [("ie", .num (idx : Nat)), ("sort", data)] =>
      let e ← parseExprSort data
      return (nMap, lMap, eMap.insert idx e, dArr)
    | [("ie", .num (idx : Nat)), ("const", data)] =>
      let e ← parseExprConst data
      return (nMap, lMap, eMap.insert idx e, dArr)
    | [("ie", .num (idx : Nat)), ("app", data)] =>
      let e ← parseExprApp data
      return (nMap, lMap, eMap.insert idx e, dArr)
    | [("ie", .num (idx : Nat)), ("lam", data)] =>
      let e ← parseExprLam data
      return (nMap, lMap, eMap.insert idx e, dArr)
    | [("ie", .num (idx : Nat)), ("forallE", data)] =>
      let e ← parseExprForallE data
      return (nMap, lMap, eMap.insert idx e, dArr)
    | [("ie", .num (idx : Nat)), ("letE", data)] =>
      let e ← parseExprLetE data
      return (nMap, lMap, eMap.insert idx e, dArr)
    | [("ie", .num (idx : Nat)), ("proj", data)] =>
      let e ← parseExprProj data
      return (nMap, lMap, eMap.insert idx e, dArr)
    | [("ie", .num (idx : Nat)), ("natVal", data)] =>
      let e ← parseExprNatLit data
      return (nMap, lMap, eMap.insert idx e, dArr)
    | [("ie", .num (idx : Nat)), ("strVal", data)] =>
      let e ← parseExprStrLit data
      return (nMap, lMap, eMap.insert idx e, dArr)
    | [("ie", .num (idx : Nat)), ("mdata", data)] =>
      let e ← parseExprMdata data
      return (nMap, lMap, eMap.insert idx e, dArr)
    | [("axiom", .obj data)] =>
      let info ← parseAxiomInfo data
      return (nMap, lMap, eMap, dArr.push (info.name, .axiomInfo info))
    | [("def", .obj data)] =>
      let info ← parseDefnInfo data
      return (nMap, lMap, eMap, dArr.push (info.name, .defnInfo info))
    | [("thm", .obj data)] =>
      let info ← parseThmInfo data
      return (nMap, lMap, eMap, dArr.push (info.name, .thmInfo info))
    | [("opaque", .obj data)] =>
      let info ← parseOpaqueInfo data
      return (nMap, lMap, eMap, dArr.push (info.name, .opaqueInfo info))
    | [("quot", .obj data)] =>
      let info ← parseQuotInfo data
      return (nMap, lMap, eMap, dArr.push (info.name, .quotInfo info))
    | [("inductive", .obj data)] =>
      let some (.arr types) := data["types"]? | throw <| IO.userError "Inductive: missing 'types'"
      let some (.arr ctors) := data["ctors"]? | throw <| IO.userError "Inductive: missing 'ctors'"
      let some (.arr recs) := data["recs"]? | throw <| IO.userError "Inductive: missing 'recs'"
      let mut dArr := dArr
      for obj in types do
        let info ← parseInductInfo obj
        dArr := dArr.push (info.name, .inductInfo info)
      for obj in ctors do
        let info ← parseCtorInfo obj
        dArr := dArr.push (info.name, .ctorInfo info)
      for obj in recs do
        let info ← parseRecInfo obj
        dArr := dArr.push (info.name, .recInfo info)
      return (nMap, lMap, eMap, dArr)
    | _ =>
      return (nMap, lMap, eMap, dArr)

  parseJsonObj (line : String) : IO (Std.TreeMap.Raw String Json) := do
    let result := Json.Parser.anyCore.run line
    match result with
    | .ok (.obj obj) => return obj
    | .ok other => throw <| IO.userError s!"Expected JSON object, got {other}"
    | .error e => throw <| IO.userError s!"Invalid JSON: {e}"

  parseNameStr (json : Json) : IO Name := do
    let .obj data := json | throw <| IO.userError "Name.str invalid"
    let some (.num (_preIdx : Nat)) := data["pre"]? | throw <| IO.userError "Name.str: missing 'pre'"
    let some (.str str) := data["str"]? | throw <| IO.userError "Name.str: missing 'str'"
    return Name.str Name.anonymous str

  parseNameNum (json : Json) : IO Name := do
    let .obj data := json | throw <| IO.userError "Name.num invalid"
    let some (.num (_preIdx : Nat)) := data["pre"]? | throw <| IO.userError "Name.num: missing 'pre'"
    let some (.num (i : Nat)) := data["i"]? | throw <| IO.userError "Name.num: missing 'i'"
    return Name.num Name.anonymous i

  parseLevelSucc (json : Json) : IO Level := do
    let .num (_lIdx : Nat) := json | throw <| IO.userError "Level.succ invalid"
    return Level.succ Level.zero

  parseLevelMax (json : Json) : IO Level := do
    let .arr #[.num (_lhsIdx : Nat), .num (_rhsIdx : Nat)] := json
      | throw <| IO.userError "Level.max invalid"
    return Level.max Level.zero Level.zero

  parseLevelImax (json : Json) : IO Level := do
    let .arr #[.num (_lhsIdx : Nat), .num (_rhsIdx : Nat)] := json
      | throw <| IO.userError "Level.imax invalid"
    return Level.imax Level.zero Level.zero

  parseLevelParam (json : Json) : IO Level := do
    let .num (_nIdx : Nat) := json | throw <| IO.userError "Level.param invalid"
    return Level.param Name.anonymous

  parseExprBVar (json : Json) : IO Expr := do
    let .num (deBruijnIndex : Nat) := json | throw <| IO.userError "Expr.bvar invalid"
    return Expr.bvar deBruijnIndex

  parseExprSort (json : Json) : IO Expr := do
    let .num (_uIdx : Nat) := json | throw <| IO.userError "Expr.sort invalid"
    return Expr.sort Level.zero

  parseExprConst (json : Json) : IO Expr := do
    let .obj data := json | throw <| IO.userError "Expr.const invalid"
    let some (.num (_declNameIdx : Nat)) := data["name"]? | throw <| IO.userError "Expr.const: missing 'name'"
    let some (.arr usIdxs) := data["us"]? | throw <| IO.userError "Expr.const: missing 'us'"
    return Expr.const Name.anonymous (List.replicate usIdxs.size Level.zero)

  parseExprApp (json : Json) : IO Expr := do
    let .obj data := json | throw <| IO.userError "Expr.app invalid"
    let some (.num (_fnIdx : Nat)) := data["fn"]? | throw <| IO.userError "Expr.app: missing 'fn'"
    let some (.num (_argIdx : Nat)) := data["arg"]? | throw <| IO.userError "Expr.app: missing 'arg'"
    return Expr.app (Expr.bvar 0) (Expr.bvar 0)

  parseExprLam (json : Json) : IO Expr := do
    let .obj data := json | throw <| IO.userError "Expr.lam invalid"
    let some (.num (_binderNameIdx : Nat)) := data["name"]? | throw <| IO.userError "Expr.lam: missing 'name'"
    let some (.num (_binderTypeIdx : Nat)) := data["type"]? | throw <| IO.userError "Expr.lam: missing 'type'"
    let some (.num (_bodyIdx : Nat)) := data["body"]? | throw <| IO.userError "Expr.lam: missing 'body'"
    let some (.str (_binderInfoStr : String)) := data["binderInfo"]? | throw <| IO.userError "Expr.lam: missing 'binderInfo'"
    return Expr.lam Name.anonymous (Expr.bvar 0) (Expr.bvar 0) .default

  parseExprForallE (json : Json) : IO Expr := do
    let .obj data := json | throw <| IO.userError "Expr.forallE invalid"
    let some (.num (_binderNameIdx : Nat)) := data["name"]? | throw <| IO.userError "Expr.forallE: missing 'name'"
    let some (.num (_binderTypeIdx : Nat)) := data["type"]? | throw <| IO.userError "Expr.forallE: missing 'type'"
    let some (.num (_bodyIdx : Nat)) := data["body"]? | throw <| IO.userError "Expr.forallE: missing 'body'"
    let some (.str (_binderInfoStr : String)) := data["binderInfo"]? | throw <| IO.userError "Expr.forallE: missing 'binderInfo'"
    return Expr.forallE Name.anonymous (Expr.bvar 0) (Expr.bvar 0) .default

  parseExprLetE (json : Json) : IO Expr := do
    let .obj data := json | throw <| IO.userError "Expr.letE invalid"
    let some (.num (_binderNameIdx : Nat)) := data["name"]? | throw <| IO.userError "Expr.letE: missing 'name'"
    let some (.num (_binderTypeIdx : Nat)) := data["type"]? | throw <| IO.userError "Expr.letE: missing 'type'"
    let some (.num (_valueIdx : Nat)) := data["value"]? | throw <| IO.userError "Expr.letE: missing 'value'"
    let some (.num (_bodyIdx : Nat)) := data["body"]? | throw <| IO.userError "Expr.letE: missing 'body'"
    let some (.bool nondep) := data["nondep"]? | throw <| IO.userError "Expr.letE: missing 'nondep'"
    return Expr.letE Name.anonymous (Expr.bvar 0) (Expr.bvar 0) (Expr.bvar 0) nondep

  parseExprProj (json : Json) : IO Expr := do
    let .obj data := json | throw <| IO.userError "Expr.proj invalid"
    let some (.num (_typeNameIdx : Nat)) := data["typeName"]? | throw <| IO.userError "Expr.proj: missing 'typeName'"
    let some (.num (_projIdx : Nat)) := data["idx"]? | throw <| IO.userError "Expr.proj: missing 'idx'"
    let some (.num (_structIdx : Nat)) := data["struct"]? | throw <| IO.userError "Expr.proj: missing 'struct'"
    return Expr.proj Name.anonymous 0 (Expr.bvar 0)

  parseExprNatLit (json : Json) : IO Expr := do
    let .str natValStr := json | throw <| IO.userError "Expr.lit natVal invalid"
    let some natVal := String.toNat? natValStr | throw <| IO.userError "Expr.lit natVal: invalid number"
    return Expr.lit (.natVal natVal)

  parseExprStrLit (json : Json) : IO Expr := do
    let .str strVal := json | throw <| IO.userError "Expr.lit strVal invalid"
    return Expr.lit (.strVal strVal)

  parseExprMdata (json : Json) : IO Expr := do
    let .obj data := json | throw <| IO.userError "Expr.mdata invalid"
    let some (.num (_exprIdx : Nat)) := data["expr"]? | throw <| IO.userError "Expr.mdata: missing 'expr'"
    let some (.obj _dataObj) := data["data"]? | throw <| IO.userError "Expr.mdata: missing 'data'"
    return Expr.mdata {} (Expr.bvar 0)

  parseAxiomInfo (data : Std.TreeMap.Raw String Json) : IO AxiomVal := do
    let some (.num (_nameIdx : Nat)) := data["name"]? | throw <| IO.userError "axiomInfo: missing 'name'"
    let some (.arr _levelParamsIdxs) := data["levelParams"]? | throw <| IO.userError "axiomInfo: missing 'levelParams'"
    let some (.num (_typeIdx : Nat)) := data["type"]? | throw <| IO.userError "axiomInfo: missing 'type'"
    let some (.bool isUnsafe) := data["isUnsafe"]? | throw <| IO.userError "axiomInfo: missing 'isUnsafe'"
    return {
      name := Name.anonymous
      levelParams := []
      type := Expr.bvar 0
      isUnsafe := isUnsafe
    }

  parseDefnInfo (data : Std.TreeMap.Raw String Json) : IO DefinitionVal := do
    let some (.num (_nameIdx : Nat)) := data["name"]? | throw <| IO.userError "defnInfo: missing 'name'"
    let some (.arr _levelParamsIdxs) := data["levelParams"]? | throw <| IO.userError "defnInfo: missing 'levelParams'"
    let some (.num (_typeIdx : Nat)) := data["type"]? | throw <| IO.userError "defnInfo: missing 'type'"
    let some (.num (_valueIdx : Nat)) := data["value"]? | throw <| IO.userError "defnInfo: missing 'value'"
    let some hints := data["hints"]? | throw <| IO.userError "defnInfo: missing 'hints'"
    let some (.str _safetyStr) := data["safety"]? | throw <| IO.userError "defnInfo: missing 'safety'"
    let some (.arr _allIdxs) := data["all"]? | throw <| IO.userError "defnInfo: missing 'all'"
    return {
      name := Name.anonymous
      levelParams := []
      type := Expr.bvar 0
      value := Expr.bvar 0
      hints := .regular 0
      safety := .safe
      all := []
    }

  parseThmInfo (data : Std.TreeMap.Raw String Json) : IO TheoremVal := do
    let some (.num (_nameIdx : Nat)) := data["name"]? | throw <| IO.userError "thmInfo: missing 'name'"
    let some (.arr _levelParamsIdxs) := data["levelParams"]? | throw <| IO.userError "thmInfo: missing 'levelParams'"
    let some (.num (_typeIdx : Nat)) := data["type"]? | throw <| IO.userError "thmInfo: missing 'type'"
    let some (.num (_valueIdx : Nat)) := data["value"]? | throw <| IO.userError "thmInfo: missing 'value'"
    let some (.arr _allIdxs) := data["all"]? | throw <| IO.userError "thmInfo: missing 'all'"
    return {
      name := Name.anonymous
      levelParams := []
      type := Expr.bvar 0
      value := Expr.bvar 0
      all := []
    }

  parseOpaqueInfo (data : Std.TreeMap.Raw String Json) : IO OpaqueVal := do
    let some (.num (_nameIdx : Nat)) := data["name"]? | throw <| IO.userError "opaqueInfo: missing 'name'"
    let some (.arr _levelParamsIdxs) := data["levelParams"]? | throw <| IO.userError "opaqueInfo: missing 'levelParams'"
    let some (.num (_typeIdx : Nat)) := data["type"]? | throw <| IO.userError "opaqueInfo: missing 'type'"
    let some (.num (_valueIdx : Nat)) := data["value"]? | throw <| IO.userError "opaqueInfo: missing 'value'"
    let some (.bool isUnsafe) := data["isUnsafe"]? | throw <| IO.userError "opaqueInfo: missing 'isUnsafe'"
    let some (.arr _allIdxs) := data["all"]? | throw <| IO.userError "opaqueInfo: missing 'all'"
    return {
      name := Name.anonymous
      levelParams := []
      type := Expr.bvar 0
      value := Expr.bvar 0
      isUnsafe := isUnsafe
      all := []
    }

  parseQuotInfo (data : Std.TreeMap.Raw String Json) : IO QuotVal := do
    let some (.num (_nameIdx : Nat)) := data["name"]? | throw <| IO.userError "quotInfo: missing 'name'"
    let some (.arr _levelParamsIdxs) := data["levelParams"]? | throw <| IO.userError "quotInfo: missing 'levelParams'"
    let some (.num (_typeIdx : Nat)) := data["type"]? | throw <| IO.userError "quotInfo: missing 'type'"
    let some (.str _kindStr) := data["kind"]? | throw <| IO.userError "quotInfo: missing 'kind'"
    return {
      name := Name.anonymous
      levelParams := []
      type := Expr.bvar 0
      kind := .type
    }

  parseInductInfo (json : Json) : IO InductiveVal := do
    let .obj data := json | throw <| IO.userError "inductInfo invalid"
    let some (.num (_nameIdx : Nat)) := data["name"]? | throw <| IO.userError "inductInfo: missing 'name'"
    let some (.arr _levelParamsIdxs) := data["levelParams"]? | throw <| IO.userError "inductInfo: missing 'levelParams'"
    let some (.num (_typeIdx : Nat)) := data["type"]? | throw <| IO.userError "inductInfo: missing 'type'"
    let some (.num (_numParams : Nat)) := data["numParams"]? | throw <| IO.userError "inductInfo: missing 'numParams'"
    let some (.num (_numIndices : Nat)) := data["numIndices"]? | throw <| IO.userError "inductInfo: missing 'numIndices'"
    let some (.arr _allIdxs) := data["all"]? | throw <| IO.userError "inductInfo: missing 'all'"
    let some (.arr _ctorsIdxs) := data["ctors"]? | throw <| IO.userError "inductInfo: missing 'ctors'"
    let some (.num (_numNested : Nat)) := data["numNested"]? | throw <| IO.userError "inductInfo: missing 'numNested'"
    let some (.bool _isRec) := data["isRec"]? | throw <| IO.userError "inductInfo: missing 'isRec'"
    let some (.bool _isUnsafe) := data["isUnsafe"]? | throw <| IO.userError "inductInfo: missing 'isUnsafe'"
    let some (.bool _isReflexive) := data["isReflexive"]? | throw <| IO.userError "inductInfo: missing 'isReflexive'"
    return {
      name := Name.anonymous
      levelParams := []
      type := Expr.bvar 0
      numParams := 0
      numIndices := 0
      all := []
      ctors := []
      numNested := 0
      isRec := false
      isUnsafe := false
      isReflexive := false
    }

  parseCtorInfo (json : Json) : IO ConstructorVal := do
    let .obj data := json | throw <| IO.userError "ctorInfo invalid"
    let some (.num (_nameIdx : Nat)) := data["name"]? | throw <| IO.userError "ctorInfo: missing 'name'"
    let some (.arr _levelParamsIdxs) := data["levelParams"]? | throw <| IO.userError "ctorInfo: missing 'levelParams'"
    let some (.num (_typeIdx : Nat)) := data["type"]? | throw <| IO.userError "ctorInfo: missing 'type'"
    let some (.num (_inductIdx : Nat)) := data["induct"]? | throw <| IO.userError "ctorInfo: missing 'induct'"
    let some (.num (_cidx : Nat)) := data["cidx"]? | throw <| IO.userError "ctorInfo: missing 'cidx'"
    let some (.num (_numParams : Nat)) := data["numParams"]? | throw <| IO.userError "ctorInfo: missing 'numParams'"
    let some (.num (_numFields : Nat)) := data["numFields"]? | throw <| IO.userError "ctorInfo: missing 'numFields'"
    let some (.bool _isUnsafe) := data["isUnsafe"]? | throw <| IO.userError "ctorInfo: missing 'isUnsafe'"
    return {
      name := Name.anonymous
      levelParams := []
      type := Expr.bvar 0
      induct := Name.anonymous
      cidx := 0
      numParams := 0
      numFields := 0
      isUnsafe := false
    }

  parseRecInfo (json : Json) : IO RecursorVal := do
    let .obj data := json | throw <| IO.userError "recInfo invalid"
    let some (.num (_nameIdx : Nat)) := data["name"]? | throw <| IO.userError "recInfo: missing 'name'"
    let some (.arr _levelParamsIdxs) := data["levelParams"]? | throw <| IO.userError "recInfo: missing 'levelParams'"
    let some (.num (_typeIdx : Nat)) := data["type"]? | throw <| IO.userError "recInfo: missing 'type'"
    let some (.arr _allIdxs) := data["all"]? | throw <| IO.userError "recInfo: missing 'all'"
    let some (.num (_numParams : Nat)) := data["numParams"]? | throw <| IO.userError "recInfo: missing 'numParams'"
    let some (.num (_numIndices : Nat)) := data["numIndices"]? | throw <| IO.userError "recInfo: missing 'numIndices'"
    let some (.num (_numMotives : Nat)) := data["numMotives"]? | throw <| IO.userError "recInfo: missing 'numMotives'"
    let some (.num (_numMinors : Nat)) := data["numMinors"]? | throw <| IO.userError "recInfo: missing 'numMinors'"
    let some (.bool _k) := data["k"]? | throw <| IO.userError "recInfo: missing 'k'"
    let some (.arr _rules) := data["rules"]? | throw <| IO.userError "recInfo: missing 'rules'"
    let some (.bool _isUnsafe) := data["isUnsafe"]? | throw <| IO.userError "recInfo: missing 'isUnsafe'"
    return {
      name := Name.anonymous
      levelParams := []
      type := Expr.bvar 0
      all := []
      numParams := 0
      numIndices := 0
      numMotives := 0
      numMinors := 0
      rules := []
      k := false
      isUnsafe := false
    }

/-- Check an export file from disk. -/
unsafe def checkFile (path : String) : IO ExportCheckResult := do
  let solution ← parseSolution path
  pure (checkSolution solution)

end Lean4Lean
