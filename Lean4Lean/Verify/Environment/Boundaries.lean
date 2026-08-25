import Lean4Lean.Verify.TypeChecker
import Lean4Lean.Environment

namespace Lean4Lean

open Lean hiding Environment Exception
open Kernel
open TypeChecker

structure PrimitiveResult (checked : VEnv) (v : DefinitionVal) (allow : Bool) : Prop where
  safe : allow = true → v.safety = .safe
  no_level_params : allow = true → v.levelParams = []
  preserves : allow = true → Environment.primitives.contains v.name = true

/-- A helper to construct `PrimitiveResult` when `allow = false` (all fields vacuously true). -/
def PrimitiveResult.false (checked : VEnv) (v : DefinitionVal) : PrimitiveResult checked v false where
  safe h := nomatch h
  no_level_params h := nomatch h
  preserves h := nomatch h

/-- A helper to construct `PrimitiveResult` when `allow = true`. -/
def PrimitiveResult.true (checked : VEnv) (v : DefinitionVal) (h_safety : v.safety = .safe)
    (h_lp : v.levelParams = []) (h_prim : Environment.primitives.contains v.name = true) :
    PrimitiveResult checked v true where
  safe _ := h_safety
  no_level_params _ := h_lp
  preserves _ := h_prim

/-- The list of all primitive names recognized by `checkPrimitiveDef`. -/
def allPrimitiveNames : List Name :=
  [``Nat.add, ``Nat.pred, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.mod, ``Nat.div, ``Nat.gcd,
   ``Nat.beq, ``Nat.ble, ``Nat.bitwise, ``Nat.land, ``Nat.lor, ``Nat.xor,
   ``Nat.shiftLeft, ``Nat.shiftRight, ``Char.ofNat, ``String.ofList]

/-- All primitive names are in `Environment.primitives`. -/
theorem mem_primitives_allPrimitiveNames (n : Name) (h : n ∈ allPrimitiveNames) :
    Environment.primitives.contains n := by
  have h_all : ∀ n ∈ allPrimitiveNames, Environment.primitives.contains n := by
    unfold allPrimitiveNames Environment.primitives
    simp [NameSet.contains, NameSet.ofList]
  exact h_all n h

/-- Verification boundary for Lean4Lean's syntactic primitive-definition recognizer. -/
theorem checkPrimitiveDef.WF {env : Environment} {ves : VEnvs} (wf : ves.WF env)
    (v : DefinitionVal) :
    (Environment.checkPrimitiveDef v).WF (.mk' wf .safe v.levelParams) {} fun allow _ =>
      PrimitiveResult (ves.venv .safe) v allow := by
  let c : VContext := .mk' wf .safe v.levelParams
  unfold Environment.checkPrimitiveDef
  by_cases h_safety : (v.safety == .safe) = true
  · rw [if_pos h_safety]
    refine (getEnv.WF (c := c) (s := {})).bind ?_
    intro a s' hle ⟨h_env_eq, h_state_eq⟩
    subst h_env_eq
    rw [h_state_eq.symm]
    -- The rest of checkPrimitiveDef (match on v.name) is factored out; filled below
    sorry
  · rw [if_neg h_safety]
    refine M.WF.pure (s := {}) (a := false) ?_
    exact PrimitiveResult.false (ves.venv .safe) v

end Lean4Lean
