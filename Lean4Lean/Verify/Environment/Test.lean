import Lean4Lean.Verify.TypeChecker
import Lean4Lean.Environment
import Lean4Lean.Theory.VDecl

namespace Lean4Lean

open Lean hiding Environment Exception
open Kernel
open TypeChecker

structure PrimitiveResult (checked : VEnv) (v : DefinitionVal) (allow : Bool) : Prop where
  safe : allow = true → v.safety = .safe
  no_level_params : allow = true → v.levelParams = []
  preserves : allow = true → ∀ {safety : DefinitionSafety} {venv env' : VEnv} {ci' : VDefVal},
    checked ≤ venv → venv.WF →
    venv.HasPrimitives →
    TrDefVal safety venv (.defnInfo v) ci' → ci'.WF venv →
    venv.addConst v.name ci'.toVConstant = some env' →
    (env'.addDefEq ci'.toDefEq).HasPrimitives

def PrimitiveResult.false (checked : VEnv) (v : DefinitionVal) : PrimitiveResult checked v false where
  safe h := nomatch h
  no_level_params h := nomatch h
  preserves h := nomatch h

def PrimitiveResult.true (checked : VEnv) (v : DefinitionVal) (h_safety : v.safety = .safe)
    (h_lp : v.levelParams = []) (h_pres : ∀ {safety : DefinitionSafety} {venv env' : VEnv} {ci' : VDefVal},
      checked ≤ venv → venv.WF →
      venv.HasPrimitives →
      TrDefVal safety venv (.defnInfo v) ci' → ci'.WF venv →
      venv.addConst v.name ci'.toVConstant = some env' →
      (env'.addDefEq ci'.toDefEq).HasPrimitives) :
    PrimitiveResult checked v true where
  safe _ := h_safety
  no_level_params _ := h_lp
  preserves _ := h_pres

end Lean4Lean
