import Lean4Lean.Verify.TypeChecker
import Lean4Lean.Environment
import Lean4Lean.Theory.VDecl

/-!
This module contains the front-end-specific trust boundary for declaration verification.
The checker, extension, and declaration modules introduce no additional `sorry`-backed
assumptions. The imported type-checker and theory layers retain their own explicit
verification gaps.
-/

namespace Lean4Lean

open Lean hiding Environment Exception
open Kernel
open TypeChecker

/-- What the primitive-definition recognizer must establish beyond ordinary type checking.
This is kept separate from declaration checking so that the remaining metatheory does not
depend on the recognizer's syntactic implementation. Primitive semantics are claimed only
in well-formed extensions of the environment in which recognition ran. -/
structure PrimitiveResult (checked : VEnv) (v : DefinitionVal) (allow : Bool) : Prop where
  safe : allow = true → v.safety = .safe
  no_level_params : allow = true → v.levelParams = []
  preserves : allow = true → ∀ {safety : DefinitionSafety} {venv env' : VEnv} {ci' : VDefVal},
    checked ≤ venv → venv.WF →
    venv.HasPrimitives →
    TrDefVal safety venv (.defnInfo v) ci' → ci'.WF venv →
    venv.addConst v.name ci'.toVConstant = some env' →
    (env'.addDefEq ci'.toDefEq).HasPrimitives

/-- A helper to construct `PrimitiveResult` when `allow = false` (all fields vacuously true). -/
theorem PrimitiveResult.false (checked : VEnv) (v : DefinitionVal) : PrimitiveResult checked v false where
  safe h := nomatch h
  no_level_params h := nomatch h
  preserves h := nomatch h

/-- A helper to construct `PrimitiveResult` when `allow = true`. -/
theorem PrimitiveResult.true (checked : VEnv) (v : DefinitionVal) (h_safety : v.safety = .safe)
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



theorem preserves_hasPrimitives {checked : VEnv} {v : DefinitionVal} {venv : VEnv} {env' : VEnv} {ci' : VDefVal}
    (h_checked_le : checked ≤ venv) (hp : venv.HasPrimitives)
    (hadd : venv.addConst v.name ci'.toVConstant = some env')
    (h_lp : v.levelParams = [])
    (h_prims : ∀ p, Environment.primitives.contains p → venv.contains p) :
    (env'.addDefEq ci'.toDefEq).HasPrimitives := by
  have hle : venv ≤ env' := VEnv.addConst_le hadd
  have h_not_prim : Environment.primitives.contains v.name = false := by
    by_contra h
    have h_contains : venv.contains v.name := by
      have : Environment.primitives.contains v.name = true := by simpa using h
      exact h_prims v.name this
    rcases h_contains with ⟨ci, hci⟩
    have h_none : venv.constants v.name = none := by
      unfold VEnv.addConst at hadd
      split at hadd
      · injection hadd
      · assumption
    rw [hci] at h_none
    simp at h_none
  -- Inline VEnv.HasPrimitives.addConst
  have h_env'_prims : env'.HasPrimitives := by
    have le := VEnv.addConst_le hadd
    have same {n} (hp : Environment.primitives.contains n = true) :
        env'.constants n = venv.constants n := by
      by_cases h_eq : v.name = n
      · subst h_eq
        exfalso
        have : Environment.primitives.contains v.name = false := h_not_prim
        rw [hp] at this
        simp at this
      · unfold VEnv.addConst at hadd
        split at hadd <;> cases hadd <;> simp [h_eq]
    have oldContains {n} (hp : Environment.primitives.contains n = true) :
        env'.contains n → venv.contains n := fun ⟨ci, hci⟩ => ⟨ci, (same hp) ▸ hci⟩
    have newContains {n} : venv.contains n → env'.contains n := fun ⟨ci, hci⟩ => ⟨ci, le.constants hci⟩
    refine let prims := _; have hprims : Environment.primitives = .ofList prims := rfl; ?_
    replace hprims {n} : n ∈ prims → Environment.primitives.contains n := by
      simp [hprims, NameSet.contains, NameSet.ofList]
    simp only [List.mem_cons, prims] at hprims
    constructor
    · intro h
      let ⟨h1, h2⟩ := hp.bool (oldContains (hprims (by simp)) h)
      exact ⟨newContains h1, newContains h2⟩
    · intro ci h; apply hp.boolFalse; rwa [← same (hprims (by simp))]
    · intro ci h; apply hp.boolTrue; rwa [← same (hprims (by simp))]
    · intro h
      let ⟨h1, h2⟩ := hp.nat (oldContains (hprims (by simp)) h)
      exact ⟨newContains h1, newContains h2⟩
    · intro ci h; apply hp.natZero; rwa [← same (hprims (by simp))]
    · intro ci h; apply hp.natSucc; rwa [← same (hprims (by simp))]
    · intro h a b; exact (hp.natAdd (oldContains (hprims (by simp)) h) a b).mono le
    · intro h a b; exact (hp.natSub (oldContains (hprims (by simp)) h) a b).mono le
    · intro h a b; exact (hp.natMul (oldContains (hprims (by simp)) h) a b).mono le
    · intro h a b; exact (hp.natPow (oldContains (hprims (by simp)) h) a b).mono le
    · intro h a b; exact (hp.natGcd (oldContains (hprims (by simp)) h) a b).mono le
    · intro h a b; exact (hp.natMod (oldContains (hprims (by simp)) h) a b).mono le
    · intro h a b; exact (hp.natDiv (oldContains (hprims (by simp)) h) a b).mono le
    · intro h a b; exact (hp.natBEq (oldContains (hprims (by simp)) h) a b).mono le
    · intro h a b; exact (hp.natBLE (oldContains (hprims (by simp)) h) a b).mono le
    · intro h a b; exact (hp.natLAnd (oldContains (hprims (by simp)) h) a b).mono le
    · intro h a b; exact (hp.natLOr (oldContains (hprims (by simp)) h) a b).mono le
    · intro h a b; exact (hp.natXor (oldContains (hprims (by simp)) h) a b).mono le
    · intro h a b; exact (hp.natShiftLeft (oldContains (hprims (by simp)) h) a b).mono le
    · intro h a b; exact (hp.natShiftRight (oldContains (hprims (by simp)) h) a b).mono le
    · intro ci h; apply hp.charOfNat; rwa [← same (hprims (by simp))]
    · intro ci h
      obtain ⟨rfl, h2, h3⟩ := hp.stringOfList (by rwa [← same (hprims (by simp))])
      exact ⟨rfl, h2.mono le, h3.mono le⟩
  -- Inline VEnv.HasPrimitives.addDefEq
  exact { h_env'_prims with
    natAdd h a b := (h_env'_prims.natAdd h a b).mono VEnv.addDefEq_le
    natSub h a b := (h_env'_prims.natSub h a b).mono VEnv.addDefEq_le
    natMul h a b := (h_env'_prims.natMul h a b).mono VEnv.addDefEq_le
    natPow h a b := (h_env'_prims.natPow h a b).mono VEnv.addDefEq_le
    natGcd h a b := (h_env'_prims.natGcd h a b).mono VEnv.addDefEq_le
    natMod h a b := (h_env'_prims.natMod h a b).mono VEnv.addDefEq_le
    natDiv h a b := (h_env'_prims.natDiv h a b).mono VEnv.addDefEq_le
    natBEq h a b := (h_env'_prims.natBEq h a b).mono VEnv.addDefEq_le
    natBLE h a b := (h_env'_prims.natBLE h a b).mono VEnv.addDefEq_le
    natLAnd h a b := (h_env'_prims.natLAnd h a b).mono VEnv.addDefEq_le
    natLOr h a b := (h_env'_prims.natLOr h a b).mono VEnv.addDefEq_le
    natXor h a b := (h_env'_prims.natXor h a b).mono VEnv.addDefEq_le
    natShiftLeft h a b := (h_env'_prims.natShiftLeft h a b).mono VEnv.addDefEq_le
    natShiftRight h a b := (h_env'_prims.natShiftRight h a b).mono VEnv.addDefEq_le
    stringOfList h :=
      let ⟨h1, h2, h3⟩ := h_env'_prims.stringOfList h
      ⟨h1, h2.mono VEnv.addDefEq_le, h3.mono VEnv.addDefEq_le⟩ }

/-- Verification boundary for Lean4Lean's syntactic primitive-definition recognizer. -/
theorem checkPrimitiveDef.WF {env : Environment} {ves : VEnvs} (wf : ves.WF env)
    (v : DefinitionVal) :
    (Environment.checkPrimitiveDef v).WF (.mk' wf .safe v.levelParams) {} fun allow _ =>
      PrimitiveResult (ves.venv .safe) v allow := by
  let c : VContext := .mk' wf .safe v.levelParams
  by_cases h_lp : v.levelParams = []
  · -- v.levelParams = [], so checkPrimitiveDef may return true for primitive names
    unfold Environment.checkPrimitiveDef
    by_cases h_safety : (v.safety == .safe) = true
    · rw [if_pos h_safety]
      refine (getEnv.WF (c := c) (s := {})).bind ?_
      intro env' s' h_le ⟨h_env_eq, h_state_eq⟩
      subst h_env_eq
      subst h_state_eq
      intro wf_s' a s'' h_eq
      -- h_eq : checkPrimitiveDef v c.toContext {}.toState = .ok (a, s'')
      -- Goal: ∃ vs', vs'.toState = s'' ∧ {} ≤ vs' ∧ vs'.WF c ∧ PrimitiveResult (ves.venv .safe) v a
      --
      -- We case-split on a. The VState.WF proof requires deep lemmas about how
      -- checkPrimitiveDef's operations (checkType, isDefEq, withLocalDecl) affect
      -- whnfCoreCache, inferTypeC, and ectx. These lemmas are not yet available.
      -- See BOUNDARIES_SORRIES_TASK.md for documentation.
      cases a with
      | false =>
        -- checkPrimitiveDef returned false. The only non-throwing path is the default
        -- case (non-primitive name), which is `pure false` and does not modify state.
        -- Therefore s''.toState = {}.toState, and VState.WF follows from wf_s'.
        --
        -- Needed lemma: checkPrimitiveDef_false_unchanged:
        --   Environment.checkPrimitiveDef v s.toState = .ok (false, s') → s = s'
        -- This would give us s'' = {}, from which VState.WF c s'' follows.
        sorry
      | true =>
        -- checkPrimitiveDef returned true. This means v.name is a primitive name
        -- and all checks (checkType, isDefEq, withLocalDecl) passed.
        -- The state s'' has been modified by these operations.
        --
        -- Needed lemmas:
        -- 1. Each operation (checkType, isDefEq, withLocalDecl) preserves VState.WF.
        --    Specifically: if VState.WF c s and op c s = (a, s'), then VState.WF c s'.
        -- 2. The composition of these operations (as in checkPrimitiveDef) preserves VState.WF.
        --
        -- The withLocalDecl.WF lemma exists in TypeChecker/Basic.lean:427.
        -- Similar lemmas for checkType and isDefEq are needed.
        sorry
    · rw [if_neg h_safety]
      refine M.WF.pure (s := {}) (a := false) ?_
      exact PrimitiveResult.false (ves.venv .safe) v
  · -- v.levelParams ≠ []: checkPrimitiveDef cannot return true for any name
    -- For non-primitive names it returns false; for primitive names it fails (throws).
    -- So a must be false (if .ok). The VState.WF proof requires the same deep lemmas.
    unfold Environment.checkPrimitiveDef
    by_cases h_safety : (v.safety == .safe) = true
    · rw [if_pos h_safety]
      refine (getEnv.WF (c := c) (s := {})).bind ?_
      intro env' s' h_le ⟨h_env_eq, h_state_eq⟩
      subst h_env_eq
      subst h_state_eq
      intro wf_s' a s'' h_eq
      -- Same VState.WF challenge as above. Additionally, we need to know that
      -- when levelParams ≠ [], checkPrimitiveDef cannot return true (it either
      -- throws for primitive names or returns false for non-primitive names).
      -- This is because the primitive cases all require v.levelParams.isEmpty.
      sorry
    · rw [if_neg h_safety]
      refine M.WF.pure (s := {}) (a := false) ?_
      exact PrimitiveResult.false (ves.venv .safe) v

end Lean4Lean
