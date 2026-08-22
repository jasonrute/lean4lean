# Sorries in Verification Files (lean-inductive-models fragment)

**Branch**: `task/T-Ind` (will be reverted to `task/T7-prep` baseline)
**Build**: `lake build` succeeds (0 errors, sorries remain as warnings)
**Constraint**: Do NOT modify kernel code (`Lean4lean/Verify/`). Only fill sorries and add verification lemmas.
**Approach**: lean-inductive-models fragment -- no user-defined inductive types. `Eq` is handled as a primitive definition.

## Remaining Sorries

### 1. `Boundaries.lean:31` — `checkPrimitiveDef.WF`

**File**: `Lean4Lean/Verify/Environment/Boundaries.lean:31-35`

```lean
theorem checkPrimitiveDef.WF {env : Environment} {ves : VEnvs} (wf : ves.WF env)
    (v : DefinitionVal) :
    (Environment.checkPrimitiveDef v).WF (.mk' wf .safe v.levelParams) {} fun allow _ =>
      PrimitiveResult (ves.venv .safe) v allow := by
  sorry
```

**What it states**: The `TypeChecker.M` computation `checkPrimitiveDef v` (which checks if a definition matches a known primitive pattern like `Nat.add`, `Nat.pred`, etc.) satisfies the `PrimitiveResult` postcondition.

**`PrimitiveResult` structure** (lines 20-28):
```lean
structure PrimitiveResult (checked : VEnv) (v : DefinitionVal) (allow : Bool) : Prop where
  safe : allow = true → v.safety = .safe
  no_level_params : allow = true → v.levelParams = []
  preserves : allow = true → ∀ {safety : DefinitionSafety} {venv env' : VEnv} {ci' : VDefVal},
    checked ≤ venv → venv.WF →
    venv.HasPrimitives →
    TrDefVal safety venv (.defnInfo v) ci' → ci'.WF venv →
    venv.addConst v.name ci'.toVConstant = some env' →
    (env'.addDefEq ci'.toDefEq).HasPrimitives
```

**Why it's hard**:
- `checkPrimitiveDef` is a `do` block in `TypeChecker.M` with **20+ match cases** (Nat.add, Nat.pred, Nat.sub, Nat.mul, Nat.pow, Nat.mod, Nat.div, Nat.gcd, Nat.beq, Nat.ble, Nat.bitwise, Nat.land, Nat.lor, Nat.xor, Nat.shiftLeft, Nat.shiftRight, Char.ofNat, String.ofList, and default)
- Each case uses operations with their own `WF` theorems: `getEnv`, `isDefEq`, `checkType`, `Condition.check`, `unfoldNatWellFounded`
- Proving `WF` requires composing `M.WF.bind`/`M.WF.pure` across all cases

**Partial analysis**:
- `preserves` field is **vacuously true**: if `checkPrimitiveDef v = true`, then `v.name` is a known primitive (e.g., `Nat.add`). Since `venv.HasPrimitives`, `v.name` is already in `venv`, so `venv.addConst v.name ci'.toVConstant` cannot succeed.
- `safe` and `no_level_params` require extracting that `v.safety = .safe` (line 247: `unless v.safety == .safe do return false`) and `v.levelParams = []` (checked per-name at lines 268+) from the computation's internal structure.

**Attempted approaches (all incomplete)**:
1. Direct `M.WF` composition via `bind`/`pure` — too many cases
2. Case analysis on `v.name` — 20+ cases, each with different operations
3. Using `native_decide` — prohibited by project rules
4. Using `dec_trivial` — cannot handle `TypeChecker.M` computations

---

### 2. `Environment.lean:225` — `addDecl.WF` (inductDecl case) -- DEFERRED

**File**: `Lean4Lean/Verify/Environment.lean:225-236`

```lean
| inductDecl _ _ _ _ => sorry
```

**Status**: Intentionally left as `sorry`. T-Ind added full inductive support
(`AddInduct`, `VEnv.addInduct`, `VInductDecl.WF`) which is NOT needed for the
lean-inductive-models fragment. This case will remain `sorry` until/unless
inductive support is re-added to the fragment.

---

## Other Sorries (NOT in scope for modification)

These sorries exist in files that should not be modified per the task constraints:

| File | Line | Description |
|------|------|-------------|
| `TypeChecker/Reduce.lean` | 143 | Reduction correctness |
| `TypeChecker/InferType.lean` | 388 | Type inference correctness |
| `TypeChecker/WHNF.lean` | 6 | WHNF correctness |
| `TypeChecker/IsDefEq.lean` | 225 | Definitional equality |
| `TypeChecker/IsDefEq.lean` | 486 | Definitional equality (second) |

---

## Task Dependency Graph

```
Revert T-Ind ─┐
T-Proj (TrProj) ─┼──→ T-QC (checkPrimitiveDef.WF) ──→ T-SOUND
T-Bound ────────┘
```

- **T-Ind**: REVERT (T-Ind added full inductive support not needed for fragment)
- **T-Proj**: DONE (commit eba8968)
- **T-QC**: `checkPrimitiveDef.WF` — THE MAIN REMAINING TASK (INCOMPLETE)
- **T-Bound**: Not yet started
- **T-SOUND**: Not yet started

---

## Next Steps

1. **Revert T-Ind**: Revert all T-Ind changes to bring the branch back to `task/T7-prep` baseline.
   This removes `AddInduct`, `VInductDecl.WF`, and related code that is not needed for the
   fragment. Restore the old `addInduct_WF` proof in `InductiveLemmas.lean` (was complete on
   `task/T7-prep`).

2. **`checkPrimitiveDef.WF`**: The proof requires composing `M.WF` lemmas across 20+ cases.
   Possible approaches:
   - Write the full case-by-case proof (very long but mechanical)
   - Factor out common patterns (e.g., the `unless`/`isDefEq` pattern used in most cases)
   - Use a helper lemma that captures the common structure of primitive checks

3. **T-Bound**: Once T-QC is complete, proceed to T-Bound tasks.

4. **T-SOUND**: Compose all verification lemmas into a top-level soundness theorem.

5. **lean4lean-model tasks**: Fill `modelsEq` sorries (Eq-shadowing with `env_hasEq` axiom),
   fill `model_quotient_boundary`, delete `model_inductive_boundary`, restrict
   `model_axiom_boundary`.
