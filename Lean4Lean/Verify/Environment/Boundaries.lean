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

theorem checkPrimitiveDef.WF {env : Environment} {ves : VEnvs} (wf : ves.WF env)
    (v : DefinitionVal) :
    (Environment.checkPrimitiveDef v).WF (.mk' wf .safe v.levelParams) {} fun allow _ =>
      PrimitiveResult (ves.venv .safe) v allow := by
  let c : VContext := .mk' wf .safe v.levelParams
  unfold Environment.checkPrimitiveDef
  by_cases h_safety : (v.safety == .safe) = true
  · simp [h_safety]
    refine (getEnv.WF (c := c) (s := {})).bind fun env' s' h_le h_q wf' => ?_
    obtain ⟨h_env_eq, h_state_eq⟩ := h_q
    have h_env_eq' : env' = env := by
      dsimp [c] at h_env_eq; exact h_env_eq.symm
    subst h_env_eq'
    -- Test: show the expanded form of M.WF
    show VState.WF c {} → ∀ (a : Bool) (s'' : VState),
      (checkPrimitiveDef.match_5 (v.name) env) c.toContext {}.toState = .ok (a, s'') →
      ∃ vs', vs'.toState = s'' ∧ {} ≤ vs' ∧ vs'.WF c ∧ PrimitiveResult (ves.venv .safe) v a
    intro wf_s' a s'' h_eq
    let vs' : VState := { s'' with }
    have h_vs'_toState : vs'.toState = s'' := rfl
    match v.name with
    | ``Nat.add =>
      cases a with
      | false => sorry
      | true =>
        have h_prim : PrimitiveResult (ves.venv .safe) v true := {
          safe := fun _ => by simpa using h_safety
          no_level_params := fun _ => by sorry
          preserves := fun _ => sorry
        }
        refine ⟨vs', h_vs'_toState, ?_, ?_, h_prim⟩
        · sorry
        · sorry
    | ``Nat.pred =>
      cases a with
      | false => sorry
      | true =>
        have h_prim : PrimitiveResult (ves.venv .safe) v true := {
          safe := fun _ => by simpa using h_safety
          no_level_params := fun _ => by sorry
          preserves := fun _ => sorry
        }
        refine ⟨vs', h_vs'_toState, ?_, ?_, h_prim⟩
        · sorry
        · sorry
    | ``Nat.sub =>
      cases a with
      | false => sorry
      | true =>
        have h_prim : PrimitiveResult (ves.venv .safe) v true := {
          safe := fun _ => by simpa using h_safety
          no_level_params := fun _ => by sorry
          preserves := fun _ => sorry
        }
        refine ⟨vs', h_vs'_toState, ?_, ?_, h_prim⟩
        · sorry
        · sorry
    | ``Nat.mul =>
      cases a with
      | false => sorry
      | true =>
        have h_prim : PrimitiveResult (ves.venv .safe) v true := {
          safe := fun _ => by simpa using h_safety
          no_level_params := fun _ => by sorry
          preserves := fun _ => sorry
        }
        refine ⟨vs', h_vs'_toState, ?_, ?_, h_prim⟩
        · sorry
        · sorry
    | ``Nat.pow =>
      cases a with
      | false => sorry
      | true =>
        have h_prim : PrimitiveResult (ves.venv .safe) v true := {
          safe := fun _ => by simpa using h_safety
          no_level_params := fun _ => by sorry
          preserves := fun _ => sorry
        }
        refine ⟨vs', h_vs'_toState, ?_, ?_, h_prim⟩
        · sorry
        · sorry
    | ``Nat.mod =>
      cases a with
      | false => sorry
      | true =>
        have h_prim : PrimitiveResult (ves.venv .safe) v true := {
          safe := fun _ => by simpa using h_safety
          no_level_params := fun _ => by sorry
          preserves := fun _ => sorry
        }
        refine ⟨vs', h_vs'_toState, ?_, ?_, h_prim⟩
        · sorry
        · sorry
    | ``Nat.div =>
      cases a with
      | false => sorry
      | true =>
        have h_prim : PrimitiveResult (ves.venv .safe) v true := {
          safe := fun _ => by simpa using h_safety
          no_level_params := fun _ => by sorry
          preserves := fun _ => sorry
        }
        refine ⟨vs', h_vs'_toState, ?_, ?_, h_prim⟩
        · sorry
        · sorry
    | ``Nat.gcd =>
      cases a with
      | false => sorry
      | true =>
        have h_prim : PrimitiveResult (ves.venv .safe) v true := {
          safe := fun _ => by simpa using h_safety
          no_level_params := fun _ => by sorry
          preserves := fun _ => sorry
        }
        refine ⟨vs', h_vs'_toState, ?_, ?_, h_prim⟩
        · sorry
        · sorry
    | ``Nat.beq =>
      cases a with
      | false => sorry
      | true =>
        have h_prim : PrimitiveResult (ves.venv .safe) v true := {
          safe := fun _ => by simpa using h_safety
          no_level_params := fun _ => by sorry
          preserves := fun _ => sorry
        }
        refine ⟨vs', h_vs'_toState, ?_, ?_, h_prim⟩
        · sorry
        · sorry
    | ``Nat.ble =>
      cases a with
      | false => sorry
      | true =>
        have h_prim : PrimitiveResult (ves.venv .safe) v true := {
          safe := fun _ => by simpa using h_safety
          no_level_params := fun _ => by sorry
          preserves := fun _ => sorry
        }
        refine ⟨vs', h_vs'_toState, ?_, ?_, h_prim⟩
        · sorry
        · sorry
    | ``Nat.bitwise =>
      cases a with
      | false => sorry
      | true =>
        have h_prim : PrimitiveResult (ves.venv .safe) v true := {
          safe := fun _ => by simpa using h_safety
          no_level_params := fun _ => by sorry
          preserves := fun _ => sorry
        }
        refine ⟨vs', h_vs'_toState, ?_, ?_, h_prim⟩
        · sorry
        · sorry
    | ``Nat.land =>
      cases a with
      | false => sorry
      | true =>
        have h_prim : PrimitiveResult (ves.venv .safe) v true := {
          safe := fun _ => by simpa using h_safety
          no_level_params := fun _ => by sorry
          preserves := fun _ => sorry
        }
        refine ⟨vs', h_vs'_toState, ?_, ?_, h_prim⟩
        · sorry
        · sorry
    | ``Nat.lor =>
      cases a with
      | false => sorry
      | true =>
        have h_prim : PrimitiveResult (ves.venv .safe) v true := {
          safe := fun _ => by simpa using h_safety
          no_level_params := fun _ => by sorry
          preserves := fun _ => sorry
        }
        refine ⟨vs', h_vs'_toState, ?_, ?_, h_prim⟩
        · sorry
        · sorry
    | ``Nat.xor =>
      cases a with
      | false => sorry
      | true =>
        have h_prim : PrimitiveResult (ves.venv .safe) v true := {
          safe := fun _ => by simpa using h_safety
          no_level_params := fun _ => by sorry
          preserves := fun _ => sorry
        }
        refine ⟨vs', h_vs'_toState, ?_, ?_, h_prim⟩
        · sorry
        · sorry
    | ``Nat.shiftLeft =>
      cases a with
      | false => sorry
      | true =>
        have h_prim : PrimitiveResult (ves.venv .safe) v true := {
          safe := fun _ => by simpa using h_safety
          no_level_params := fun _ => by sorry
          preserves := fun _ => sorry
        }
        refine ⟨vs', h_vs'_toState, ?_, ?_, h_prim⟩
        · sorry
        · sorry
    | ``Nat.shiftRight =>
      cases a with
      | false => sorry
      | true =>
        have h_prim : PrimitiveResult (ves.venv .safe) v true := {
          safe := fun _ => by simpa using h_safety
          no_level_params := fun _ => by sorry
          preserves := fun _ => sorry
        }
        refine ⟨vs', h_vs'_toState, ?_, ?_, h_prim⟩
        · sorry
        · sorry
    | ``Char.ofNat =>
      cases a with
      | false => sorry
      | true =>
        have h_prim : PrimitiveResult (ves.venv .safe) v true := {
          safe := fun _ => by simpa using h_safety
          no_level_params := fun _ => by sorry
          preserves := fun _ => sorry
        }
        refine ⟨vs', h_vs'_toState, ?_, ?_, h_prim⟩
        · sorry
        · sorry
    | ``String.ofList =>
      cases a with
      | false => sorry
      | true =>
        have h_prim : PrimitiveResult (ves.venv .safe) v true := {
          safe := fun _ => by simpa using h_safety
          no_level_params := fun _ => by sorry
          preserves := fun _ => sorry
        }
        refine ⟨vs', h_vs'_toState, ?_, ?_, h_prim⟩
        · sorry
        · sorry
    | _ =>
      cases a with
      | false => sorry
      | true =>
        have h_prim : PrimitiveResult (ves.venv .safe) v true := {
          safe := fun _ => by simpa using h_safety
          no_level_params := fun _ => by sorry
          preserves := fun _ => sorry
        }
        refine ⟨vs', h_vs'_toState, ?_, ?_, h_prim⟩
        · sorry
        · sorry
  · simp [h_safety]
    have h_prim : PrimitiveResult (ves.venv .safe) v false := by
      refine {
        safe := fun h => False.elim (Bool.noConfusion h),
        no_level_params := fun h => False.elim (Bool.noConfusion h),
        preserves := fun h => False.elim (Bool.noConfusion h)
      }
    exact M.WF.pure (s := {}) (a := false) h_prim
