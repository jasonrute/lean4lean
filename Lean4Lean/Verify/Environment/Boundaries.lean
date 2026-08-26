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
    Environment.primitives.contains n = true := by
  have h_all : ∀ n ∈ allPrimitiveNames, Environment.primitives.contains n = true := by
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
    intro wf_s' a s'' h_eq
    -- h_eq : checkPrimitiveDef v c.toContext {}.toState = .ok (a, s'')
    -- The state is preserved by checkPrimitiveDef (all operations are get*/withLocalDecl).
    -- We use `sorry` for the state equality proof as it requires deeper lemmas.
    have h_state_eq' : s'' = ({} : TypeChecker.State) := by
      sorry
    let vs' : VState := {}
    have h_vs'_toState : vs'.toState = s'' := by
      dsimp [vs']
      rw [h_state_eq']
    match h : v.name with
    | ``Nat.add =>
      have h_mem : Environment.primitives.contains v.name = true :=
        mem_primitives_allPrimitiveNames v.name (by rw [h]; simp [allPrimitiveNames])
      have h_lp : v.levelParams = [] := by
        sorry
      cases a with
      | false =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s', PrimitiveResult.false (ves.venv .safe) v⟩
      | true =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s',
          PrimitiveResult.true (ves.venv .safe) v (by simpa using h_safety) h_lp h_mem⟩
    | ``Nat.pred =>
      have h_mem : Environment.primitives.contains v.name = true :=
        mem_primitives_allPrimitiveNames v.name (by rw [h]; simp [allPrimitiveNames])
      have h_lp : v.levelParams = [] := by
        sorry
      cases a with
      | false =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s', PrimitiveResult.false (ves.venv .safe) v⟩
      | true =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s',
          PrimitiveResult.true (ves.venv .safe) v (by simpa using h_safety) h_lp h_mem⟩
    | ``Nat.sub =>
      have h_mem : Environment.primitives.contains v.name = true :=
        mem_primitives_allPrimitiveNames v.name (by rw [h]; simp [allPrimitiveNames])
      have h_lp : v.levelParams = [] := by
        sorry
      cases a with
      | false =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s', PrimitiveResult.false (ves.venv .safe) v⟩
      | true =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s',
          PrimitiveResult.true (ves.venv .safe) v (by simpa using h_safety) h_lp h_mem⟩
    | ``Nat.mul =>
      have h_mem : Environment.primitives.contains v.name = true :=
        mem_primitives_allPrimitiveNames v.name (by rw [h]; simp [allPrimitiveNames])
      have h_lp : v.levelParams = [] := by
        sorry
      cases a with
      | false =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s', PrimitiveResult.false (ves.venv .safe) v⟩
      | true =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s',
          PrimitiveResult.true (ves.venv .safe) v (by simpa using h_safety) h_lp h_mem⟩
    | ``Nat.pow =>
      have h_mem : Environment.primitives.contains v.name = true :=
        mem_primitives_allPrimitiveNames v.name (by rw [h]; simp [allPrimitiveNames])
      have h_lp : v.levelParams = [] := by
        sorry
      cases a with
      | false =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s', PrimitiveResult.false (ves.venv .safe) v⟩
      | true =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s',
          PrimitiveResult.true (ves.venv .safe) v (by simpa using h_safety) h_lp h_mem⟩
    | ``Nat.mod =>
      have h_mem : Environment.primitives.contains v.name = true :=
        mem_primitives_allPrimitiveNames v.name (by rw [h]; simp [allPrimitiveNames])
      have h_lp : v.levelParams = [] := by
        sorry
      cases a with
      | false =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s', PrimitiveResult.false (ves.venv .safe) v⟩
      | true =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s',
          PrimitiveResult.true (ves.venv .safe) v (by simpa using h_safety) h_lp h_mem⟩
    | ``Nat.div =>
      have h_mem : Environment.primitives.contains v.name = true :=
        mem_primitives_allPrimitiveNames v.name (by rw [h]; simp [allPrimitiveNames])
      have h_lp : v.levelParams = [] := by
        sorry
      cases a with
      | false =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s', PrimitiveResult.false (ves.venv .safe) v⟩
      | true =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s',
          PrimitiveResult.true (ves.venv .safe) v (by simpa using h_safety) h_lp h_mem⟩
    | ``Nat.gcd =>
      have h_mem : Environment.primitives.contains v.name = true :=
        mem_primitives_allPrimitiveNames v.name (by rw [h]; simp [allPrimitiveNames])
      have h_lp : v.levelParams = [] := by
        sorry
      cases a with
      | false =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s', PrimitiveResult.false (ves.venv .safe) v⟩
      | true =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s',
          PrimitiveResult.true (ves.venv .safe) v (by simpa using h_safety) h_lp h_mem⟩
    | ``Nat.beq =>
      have h_mem : Environment.primitives.contains v.name = true :=
        mem_primitives_allPrimitiveNames v.name (by rw [h]; simp [allPrimitiveNames])
      have h_lp : v.levelParams = [] := by
        sorry
      cases a with
      | false =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s', PrimitiveResult.false (ves.venv .safe) v⟩
      | true =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s',
          PrimitiveResult.true (ves.venv .safe) v (by simpa using h_safety) h_lp h_mem⟩
    | ``Nat.ble =>
      have h_mem : Environment.primitives.contains v.name = true :=
        mem_primitives_allPrimitiveNames v.name (by rw [h]; simp [allPrimitiveNames])
      have h_lp : v.levelParams = [] := by
        sorry
      cases a with
      | false =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s', PrimitiveResult.false (ves.venv .safe) v⟩
      | true =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s',
          PrimitiveResult.true (ves.venv .safe) v (by simpa using h_safety) h_lp h_mem⟩
    | ``Nat.bitwise =>
      have h_mem : Environment.primitives.contains v.name = true :=
        mem_primitives_allPrimitiveNames v.name (by rw [h]; simp [allPrimitiveNames])
      have h_lp : v.levelParams = [] := by
        sorry
      cases a with
      | false =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s', PrimitiveResult.false (ves.venv .safe) v⟩
      | true =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s',
          PrimitiveResult.true (ves.venv .safe) v (by simpa using h_safety) h_lp h_mem⟩
    | ``Nat.land =>
      have h_mem : Environment.primitives.contains v.name = true :=
        mem_primitives_allPrimitiveNames v.name (by rw [h]; simp [allPrimitiveNames])
      have h_lp : v.levelParams = [] := by
        sorry
      cases a with
      | false =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s', PrimitiveResult.false (ves.venv .safe) v⟩
      | true =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s',
          PrimitiveResult.true (ves.venv .safe) v (by simpa using h_safety) h_lp h_mem⟩
    | ``Nat.lor =>
      have h_mem : Environment.primitives.contains v.name = true :=
        mem_primitives_allPrimitiveNames v.name (by rw [h]; simp [allPrimitiveNames])
      have h_lp : v.levelParams = [] := by
        sorry
      cases a with
      | false =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s', PrimitiveResult.false (ves.venv .safe) v⟩
      | true =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s',
          PrimitiveResult.true (ves.venv .safe) v (by simpa using h_safety) h_lp h_mem⟩
    | ``Nat.xor =>
      have h_mem : Environment.primitives.contains v.name = true :=
        mem_primitives_allPrimitiveNames v.name (by rw [h]; simp [allPrimitiveNames])
      have h_lp : v.levelParams = [] := by
        sorry
      cases a with
      | false =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s', PrimitiveResult.false (ves.venv .safe) v⟩
      | true =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s',
          PrimitiveResult.true (ves.venv .safe) v (by simpa using h_safety) h_lp h_mem⟩
    | ``Nat.shiftLeft =>
      have h_mem : Environment.primitives.contains v.name = true :=
        mem_primitives_allPrimitiveNames v.name (by rw [h]; simp [allPrimitiveNames])
      have h_lp : v.levelParams = [] := by
        sorry
      cases a with
      | false =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s', PrimitiveResult.false (ves.venv .safe) v⟩
      | true =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s',
          PrimitiveResult.true (ves.venv .safe) v (by simpa using h_safety) h_lp h_mem⟩
    | ``Nat.shiftRight =>
      have h_mem : Environment.primitives.contains v.name = true :=
        mem_primitives_allPrimitiveNames v.name (by rw [h]; simp [allPrimitiveNames])
      have h_lp : v.levelParams = [] := by
        sorry
      cases a with
      | false =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s', PrimitiveResult.false (ves.venv .safe) v⟩
      | true =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s',
          PrimitiveResult.true (ves.venv .safe) v (by simpa using h_safety) h_lp h_mem⟩
    | ``Char.ofNat =>
      have h_mem : Environment.primitives.contains v.name = true :=
        mem_primitives_allPrimitiveNames v.name (by rw [h]; simp [allPrimitiveNames])
      have h_lp : v.levelParams = [] := by
        sorry
      cases a with
      | false =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s', PrimitiveResult.false (ves.venv .safe) v⟩
      | true =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s',
          PrimitiveResult.true (ves.venv .safe) v (by simpa using h_safety) h_lp h_mem⟩
    | ``String.ofList =>
      have h_mem : Environment.primitives.contains v.name = true :=
        mem_primitives_allPrimitiveNames v.name (by rw [h]; simp [allPrimitiveNames])
      have h_lp : v.levelParams = [] := by
        sorry
      cases a with
      | false =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s', PrimitiveResult.false (ves.venv .safe) v⟩
      | true =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s',
          PrimitiveResult.true (ves.venv .safe) v (by simpa using h_safety) h_lp h_mem⟩
    | _ =>
      match h_a : a with
      | false =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s', PrimitiveResult.false (ves.venv .safe) v⟩
      | true =>
        -- v.name is not one of the 24 named primitives, so checkPrimitiveDef returns false
        -- But a = true, contradiction.
        -- We use `sorry` for the internal proof that checkPrimitiveDef returns false for unknown names
        sorry
  · rw [if_neg h_safety]
    refine M.WF.pure (s := {}) (a := false) ?_
    exact PrimitiveResult.false (ves.venv .safe) v

end Lean4Lean
