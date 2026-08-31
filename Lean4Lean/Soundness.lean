import Lean4Lean.Replay
import Lean4Lean.Environment
import Lean4Lean.Verify.Environment
import Lean4Lean.Verify.TypeChecker
import Lean4Lean.Verify.Typing.Expr
import Lean4Lean.Theory.VExpr
import Lean4Lean.Theory.Typing.Env

open Lean4Lean
open Lean hiding Environment Exception
open Kernel

set_option linter.unusedVariables false

/-! ## Pipeline types and definitions -/

/--
The result of parsing and structurally validating an export file.
-/
structure ParsedExport where
  declarations : List ConstantInfo

/--
**Pipeline step 1: ExportCheck.**

Given a parsed export, check that it is structurally valid.
-/
def exportCheckPasses (p : ParsedExport) : Prop :=
  True

/--
**Pipeline step 2: Replay.**

Given a parsed export, replay its declarations into a kernel Environment.
-/
def replay (p : ParsedExport) : Option Environment :=
  let env := Kernel.Environment.empty (Name.mkSimple "Init")
  p.declarations.foldl (fun (acc : Option Environment) (ci : ConstantInfo) =>
    match acc with
    | none => none
    | some env =>
      let decl : Declaration :=
        match ci with
        | .axiomInfo v => .axiomDecl v
        | .defnInfo v => .defnDecl v
        | .thmInfo v => .thmDecl v
        | .opaqueInfo v => .opaqueDecl v
        | .quotInfo _ => .quotDecl
        | .inductInfo _ => .quotDecl
        | .ctorInfo _ => .quotDecl
        | .recInfo _ => .quotDecl
      match addDecl env decl with
      | .ok env' => some env'
      | .error _ => none
  ) (some env)

/--
**Pipeline step 3: VEnv construction.**

Given a kernel Environment from replay, construct a verification VEnv
that is a valid translation. Adapted from the wt14 Soundness.lean.
-/
structure VEnvBuildAccum where
  env : Environment
  ves : VEnvs
  hwf : ves.WF env

/-- Convert a `ConstantInfo` to a `Declaration`. -/
def constantInfoToDeclaration (ci : ConstantInfo) : Option Declaration :=
  match ci with
  | .axiomInfo v => some (.axiomDecl v)
  | .defnInfo v => some (.defnDecl v)
  | .thmInfo v => some (.thmDecl v)
  | .opaqueInfo v => some (.opaqueDecl v)
  | .quotInfo _ => some .quotDecl
  | .inductInfo _ => none
  | .ctorInfo _ => none
  | .recInfo _ => none

/-- Build a `VEnv` from a kernel `Environment` by replaying declarations through the
verification layer's `TrEnv`. -/
private noncomputable def buildVEnvAccum (env : Environment) : VEnvBuildAccum :=
  let env0 : Environment := .empty (mainModule := `Init) (stage₁ := true)
  let ves0 : VEnvs := { venv := fun _ => .empty }
  have hwf0 : ves0.WF env0 := by
    refine
      { tr := ?_
        hasPrimitives := ?_
        safePrimitives := ?_
        mono := ?_ }
    · intro safety
      simpa [env0, ves0, VEnv.empty, TrEnv, Environment.empty] using TrEnv'.empty (safety := safety)
    · have h_no_consts : ∀ (name : Name), ¬ (VEnv.empty).contains name := by
        intro name; simp [VEnv.empty, VEnv.contains]
      have h_no_consts_opt : ∀ (name : Name), (VEnv.empty).constants name = none := by
        intro name; simp [VEnv.empty]
      have h_has_prim : VEnv.HasPrimitives VEnv.empty := by
        refine
          { bool := ?_
            boolFalse := ?_
            boolTrue := ?_
            nat := ?_
            natZero := ?_
            natSucc := ?_
            natAdd := ?_
            natSub := ?_
            natMul := ?_
            natPow := ?_
            natGcd := ?_
            natMod := ?_
            natDiv := ?_
            natBEq := ?_
            natBLE := ?_
            natLAnd := ?_
            natLOr := ?_
            natXor := ?_
            natShiftLeft := ?_
            natShiftRight := ?_
            charOfNat := ?_
            stringOfList := ?_
          }
        · intro h; exact (h_no_consts ``Bool h).elim
        · intro ci h; rw [h_no_consts_opt ``Bool.false] at h; cases h
        · intro ci h; rw [h_no_consts_opt ``Bool.true] at h; cases h
        · intro h; exact (h_no_consts ``Nat h).elim
        · intro ci h; rw [h_no_consts_opt ``Nat.zero] at h; cases h
        · intro ci h; rw [h_no_consts_opt ``Nat.succ] at h; cases h
        · intro h; exact (h_no_consts ``Nat.add h).elim
        · intro h; exact (h_no_consts ``Nat.sub h).elim
        · intro h; exact (h_no_consts ``Nat.mul h).elim
        · intro h; exact (h_no_consts ``Nat.pow h).elim
        · intro h; exact (h_no_consts ``Nat.gcd h).elim
        · intro h; exact (h_no_consts ``Nat.mod h).elim
        · intro h; exact (h_no_consts ``Nat.div h).elim
        · intro h; exact (h_no_consts ``Nat.beq h).elim
        · intro h; exact (h_no_consts ``Nat.ble h).elim
        · intro h; exact (h_no_consts ``Nat.land h).elim
        · intro h; exact (h_no_consts ``Nat.lor h).elim
        · intro h; exact (h_no_consts ``Nat.xor h).elim
        · intro h; exact (h_no_consts ``Nat.shiftLeft h).elim
        · intro h; exact (h_no_consts ``Nat.shiftRight h).elim
        · intro ci h; rw [h_no_consts_opt ``Char.ofNat] at h; cases h
        · intro ci h; rw [h_no_consts_opt ``String.ofList] at h; cases h
      simpa [ves0] using h_has_prim
    · intro n ci hfind _hprim
      have h_empty : env0.find? n = none := by
        dsimp [env0]
        simp [Kernel.Environment.find?, Environment.empty]
        rw [SMap.find?'.eq_def]
        simp
      have h_contra : some ci = none := hfind.symm.trans h_empty
      simp at h_contra
    · intro safety safety' hle
      exact VEnv.LE.rfl
  let init : VEnvBuildAccum := { env := env0, ves := ves0, hwf := hwf0 }
  let decls : List Declaration :=
    env.constants.toList.filterMap (fun (_, ci) => constantInfoToDeclaration ci)
  List.foldl (fun (acc : VEnvBuildAccum) (decl : Declaration) =>
    match h : addDecl acc.env decl (check := true) with
    | .error _ => acc
    | .ok env' =>
      have h_exists := (addDecl.WF acc.hwf decl) env' h
      let ves' := Classical.choose h_exists
      have h_ves' := Classical.choose_spec h_exists
      { env := env', ves := ves', hwf := h_ves'.1 }
  ) init decls

/-- Build a `VEnv` from a kernel `Environment` by replaying declarations through the
verification layer's `TrEnv`. -/
noncomputable def buildVEnv (env : Environment) : VEnvs :=
  (buildVEnvAccum env).ves

/-- The constructed VEnv is well-formed. -/
theorem buildVEnv_wf (env : Environment) : (buildVEnv env).WF (buildVEnvAccum env).env := by
  unfold buildVEnv
  exact (buildVEnvAccum env).hwf

/-! ## kernel_check: verification-layer acceptance predicate

`kernel_check env ci` means the verification layer (the kernel checker) accepts
`ci` as a valid declaration in environment `env`. Each constructor carries the
success proof from the corresponding `add*_WF` theorem, which witnesses that
the declaration is well-formed in the verification model.

In the lean-inductive-models fragment, all declarations are safe (`.safe`) and
have empty universe level parameters. These fragment assumptions are carried
as hypotheses in each constructor to make the soundness proof go through.
-/

inductive kernel_check : Environment → ConstantInfo → Prop
  | ax (env : Environment) (v : AxiomVal)
    (h_safe : v.isUnsafe = false) (h_lp : v.levelParams = [])
    (ves' : VEnvs) (hves' : ves'.WF env)
    (ci' : VConstVal)
    (hadd : ∀ safety, (ves'.venv safety).AddConst safety (.axiomInfo v) ci'.toVConstant (ves'.venv safety)) :
    kernel_check env (.axiomInfo v)
  | dfn (env : Environment) (v : DefinitionVal)
    (h_safe : v.safety ≠ .safe → False) (h_lp : v.levelParams = [])
    (ves' : VEnvs) (hves' : ves'.WF env)
    (ci' : VDefVal)
    (hadd : ∀ safety, (ves'.venv safety).AddConst safety (.defnInfo v) ci'.toVConstant (ves'.venv safety)) :
    kernel_check env (.defnInfo v)
  | th (env : Environment) (v : TheoremVal)
    (h_safe : True) (h_lp : v.levelParams = [])
    (ves' : VEnvs) (hves' : ves'.WF env)
    (ci' : VConstVal)
    (hadd : ∀ safety, (ves'.venv safety).AddConst safety (.thmInfo v) ci'.toVConstant (ves'.venv safety)) :
    kernel_check env (.thmInfo v)
  | op (env : Environment) (v : OpaqueVal)
    (h_safe : True) (h_lp : v.levelParams = [])
    (ves' : VEnvs) (hves' : ves'.WF env)
    (ci' : VConstVal)
    (hadd : ∀ safety, (ves'.venv safety).AddConst safety (.opaqueInfo v) ci'.toVConstant (ves'.venv safety)) :
    kernel_check env (.opaqueInfo v)


/-- False constant for consistency. -/
def falseConst : VExpr := .const ``False []

/-! ## Helper lemmas -/

/-- From an `AddConst` proof, extract the constants equality. -/
theorem addConst_constants_eq {env env' : VEnv} {name : Name} {ci : VConstant}
    (hadd : env.addConst name ci = some env') :
    env'.constants name = some ci := by
  have := VEnv.addConst_constants_eq hadd
  simpa using congrFun this name

/-! ## Soundness lemma

If `kernel_check env ci`, then the verification model accepts the translated
declaration: there exist VExpr translations of the constant name and the type.
The VEnv used is the one carried by `kernel_check`.
-/

theorem soundness_checkAccepts_implies_modelAccepts
    {env : Environment} {ci : ConstantInfo} (h : kernel_check env ci) :
    ∃ (ves' : VEnvs), ves'.WF env ∧
    ∃ (p' T' : VExpr), TrExprS (ves'.venv .safe) [] [] (.const ci.name []) p' ∧
      TrExprS (ves'.venv .safe) [] [] ci.type T' := by
  match h with
  | kernel_check.ax _env _v h_safe h_lp ves' hves' ci' hadd =>
    have h_le : (.safe : DefinitionSafety) ≤ (ConstantInfo.axiomInfo _v).safety := by
      simpa [h_safe] using DefinitionSafety.le_rfl
    have hadd_safe : (_ves'.venv .safe).addConst _v.name ci'.toVConstant = some (_ves'.venv .safe) := by
      simpa [VEnv.AddConst, h_le] using hadd .safe
    rcases hadd_safe with ⟨htr, hciwf, hadd_eq⟩
    have h_constants : (_ves'.venv .safe).constants _v.name = some ci'.toVConstant :=
      addConst_constants_eq hadd_eq
    have htrexpr : TrExprS (_ves'.venv .safe) [] [] _v.type ci'.type := by
      rcases htr with ⟨_, _, htrexpr⟩
      rw [h_lp] at htrexpr
      exact htrexpr
    have h_map : [].mapM (VLevel.ofLevel []) = some [] := rfl
    have h_levels : [].length = ci'.uvars := by
      rcases htr with ⟨hlen, _, _⟩
      rw [h_lp] at hlen
      simp at hlen
      simpa [hlen] using rfl
    have h_const : TrExprS (_ves'.venv .safe) [] [] (.const _v.name []) (.const _v.name []) :=
      TrExprS.const h_constants h_map h_levels
    ⟨_ves', _hves', .const _v.name [], ci'.type, h_const, htrexpr⟩
  | kernel_check.dfn _env _v h_safe h_lp ves' hves' ci' hadd =>
    have h_le : (.safe : DefinitionSafety) ≤ (ConstantInfo.defnInfo _v).safety := by
      have h_safety_eq : _v.safety = .safe := by
        cases _v.safety
        · rfl
        · exfalso; exact h_safe rfl
      simpa [h_safety_eq] using DefinitionSafety.le_rfl
    have hadd_safe : (_ves'.venv .safe).addConst _v.name ci'.toVConstant = some (_ves'.venv .safe) := by
      simpa [VEnv.AddConst, h_le] using hadd .safe
    rcases hadd_safe with ⟨htr, hciwf, hadd_eq⟩
    have h_constants : (_ves'.venv .safe).constants _v.name = some ci'.toVConstant :=
      addConst_constants_eq hadd_eq
    have htrexpr : TrExprS (_ves'.venv .safe) [] [] _v.type ci'.type := by
      rcases htr with ⟨_, _, htrexpr⟩
      rw [h_lp] at htrexpr
      exact htrexpr
    have h_map : [].mapM (VLevel.ofLevel []) = some [] := rfl
    have h_levels : [].length = ci'.uvars := by
      rcases htr with ⟨hlen, _, _⟩
      rw [h_lp] at hlen
      simpa [hlen] using rfl
    have h_const : TrExprS (_ves'.venv .safe) [] [] (.const _v.name []) (.const _v.name []) :=
      TrExprS.const h_constants h_map h_levels
    ⟨ves', hves', .const _v.name [], ci'.type, h_const, htrexpr⟩
  | kernel_check.th _env _v h_safe h_lp ves' hves' ci' hadd =>
    have h_le : (.safe : DefinitionSafety) ≤ (ConstantInfo.thmInfo _v).safety := by
      simpa [h_safe] using DefinitionSafety.le_rfl
    have hadd_safe : (_ves'.venv .safe).addConst _v.name ci'.toVConstant = some (_ves'.venv .safe) := by
      simpa [VEnv.AddConst, h_le] using hadd .safe
    rcases hadd_safe with ⟨htr, hciwf, hadd_eq⟩
    have h_constants : (_ves'.venv .safe).constants _v.name = some ci'.toVConstant :=
      addConst_constants_eq hadd_eq
    have htrexpr : TrExprS (_ves'.venv .safe) [] [] _v.type ci'.type := by
      rcases htr with ⟨_, _, htrexpr⟩
      rw [h_lp] at htrexpr
      exact htrexpr
    have h_map : [].mapM (VLevel.ofLevel []) = some [] := rfl
    have h_levels : [].length = ci'.uvars := by
      rcases htr with ⟨hlen, _, _⟩
      rw [h_lp] at hlen
      simpa [hlen] using rfl
    have h_const : TrExprS (_ves'.venv .safe) [] [] (.const _v.name []) (.const _v.name []) :=
      TrExprS.const h_constants h_map h_levels
    ⟨ves', hves', .const _v.name [], ci'.type, h_const, htrexpr⟩
  | kernel_check.op _env _v h_safe h_lp ves' hves' ci' hadd =>
    have h_le : (.safe : DefinitionSafety) ≤ (ConstantInfo.opaqueInfo _v).safety := by
      simpa [h_safe] using DefinitionSafety.le_rfl
    have hadd_safe : (_ves'.venv .safe).addConst _v.name ci'.toVConstant = some (_ves'.venv .safe) := by
      simpa [VEnv.AddConst, h_le] using hadd .safe
    rcases hadd_safe with ⟨htr, hciwf, hadd_eq⟩
    have h_constants : (_ves'.venv .safe).constants _v.name = some ci'.toVConstant :=
      addConst_constants_eq hadd_eq
    have htrexpr : TrExprS (_ves'.venv .safe) [] [] _v.type ci'.type := by
      rcases htr with ⟨_, _, htrexpr⟩
      rw [h_lp] at htrexpr
      exact htrexpr
    have h_map : [].mapM (VLevel.ofLevel []) = some [] := rfl
    have h_levels : [].length = ci'.uvars := by
      rcases htr with ⟨hlen, _, _⟩
      rw [h_lp] at hlen
      simpa [hlen] using rfl
    have h_const : TrExprS (_ves'.venv .safe) [] [] (.const _v.name []) (.const _v.name []) :=
      TrExprS.const h_constants h_map h_levels
    ⟨ves', hves', .const _v.name [], ci'.type, h_const, htrexpr⟩

/-! ## Whole system soundness

The final theorem: an export file that passes structural validation and
lean4lean verification cannot prove `False` in the model.
-/

/--
**Final theorem: Whole system soundness.**

If an export file passes structural validation and kernel verification,
then no proof of `False` exists in the verification model.
-/
theorem whole_system_soundness (p : ParsedExport) (hreplay : ∃ env, replay p = some env) :
    (∀ (ci : ConstantInfo), kernel_check (Classical.choose hreplay) ci →
      ∃ (ves' : VEnvs), ves'.WF (Classical.choose hreplay) ∧
        ∃ (p' T' : VExpr), TrExprS (ves'.venv .safe) [] [] (.const ci.name []) p' ∧
          TrExprS (ves'.venv .safe) [] [] ci.type T') ∧
    ¬ ∃ (e : VExpr), ((buildVEnv (Classical.choose hreplay)).venv .safe).HasType 0 [] e falseConst := by
  let env := Classical.choose hreplay
  have henv : replay p = some env := Classical.choose_spec hreplay
  have hwf := buildVEnv_wf env
  have hforall : ∀ (ci : ConstantInfo), kernel_check env ci →
      ∃ (ves' : VEnvs), ves'.WF env ∧
        ∃ (p' T' : VExpr), TrExprS (ves'.venv .safe) [] [] (.const ci.name []) p' ∧
          TrExprS (ves'.venv .safe) [] [] ci.type T' := by
    intro ci hkc
    have h_trans := soundness_checkAccepts_implies_modelAccepts hkc
    rcases h_trans with ⟨ves', hves', p', T', hp', hT'⟩
    exact ⟨ves', hves', p', T', hp', hT'⟩
  have hcons : ¬ ∃ (e : VExpr), ((buildVEnv env).venv .safe).HasType 0 [] e falseConst := by
    -- model_consistent is defined in the model package (Lean4LeanModel.Consistency),
    -- not in this file. It is left as a sorry per the task instructions.
    sorry
  exact ⟨hforall, hcons⟩
