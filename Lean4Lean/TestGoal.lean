import Lean4Lean.Verify.TypeChecker
import Lean4Lean.Environment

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

example {env : Environment} {ves : VEnvs} (wf : ves.WF env) (v : DefinitionVal)
    (h_safety : (v.safety == .safe) = true) : 
    (Environment.checkPrimitiveDef v).WF (.mk' wf .safe v.levelParams) {} fun allow _ =>
      PrimitiveResult (ves.venv .safe) v allow := by
  let c : VContext := .mk' wf .safe v.levelParams
  unfold Environment.checkPrimitiveDef
  simp [h_safety]
  -- goal: M.WF c {} (do ...) (fun allow _ => PrimitiveResult ...)
  -- Use split to break through the if chain
  split <;> trace_state <;> sorry

end Lean4Lean
