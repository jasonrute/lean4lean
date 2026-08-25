# lean4lean: Fix `checkPrimitiveDef.WF`

## Branch: `task/T-Ind`

## Current state (uncommitted)

| File | What changed | Verdict |
|------|-------------|---------|
| `Primitive.lean` | `isDefEq v.type` removed (~20 lines) | Correct, done |
| `Inductive.lean` | `VInductDecl.WF` + `allConsts` defined | Correct, done |
| `InductiveLemmas.lean` | Updated for new `VInductDecl` | Correct, done |
| `Boundaries.lean` | New proof attempt with 2 `sorry`s | **Needs rework** |

## What's wrong with the current `Boundaries.lean` proof

1. **`preserves` weakened to `True`** (line 24). Original requires proving `HasPrimitives`
   is preserved. This weakens the theorem. Must restore.

2. **`ectx` hole** (lines 72, 83). The proof tries `{ h_wf with ectx := ?_ }` to build
   `vs'.WF c` for `vs' := { {} with toState := s' }`. This fails — `h_wf` is about state
   `{}`, but `vs'` has a different `toState`. The `VState.WF` fields (`ngen_wf`, `trctx`,
   etc.) still reference `s.ngen` = `{}.ngen`, not `s'.ngen`. The `addEquiv.WF` pattern
   (EquivManager.lean:316) only works because `addEquiv` only changes `eqvManager`, leaving
   `ngen` unchanged.

3. **Fundamental issue**: `M.WF` requires producing `vs'.WF c` for arbitrary `s'`. Without
   knowing what `checkPrimitiveDef` does to the state, we can't construct this proof.

## Correct approach: `M.WF.bind` chaining

Chain through the computation using `M.WF.bind`. Each step produces its own VState.
State is threaded automatically — no need to construct a VState for an arbitrary final state.

### Pattern (from `checkConstantValCore.WF`, Checker.lean:69)

```lean
unfold checkConstantVal
refine (TypeChecker.M.WF.liftExcept (...)).bind fun _ _ _ h => ?_
refine (...).bind fun _ _ _ h => ?_
```

### `checkPrimitiveDef` after removing `isDefEq v.type`

```lean
def checkPrimitiveDef (v : DefinitionVal) : M Bool := do
  unless v.safety == .safe do return false    -- (1) safety
  let env ← getEnv                             -- (2) read env
  match v.name with                             -- (3) match
  | ``Nat.add =>
    unless env.contains ``Nat && v.levelParams.isEmpty do fail  -- env.contains + isEmpty
    let add := mkApp2 v.value
    unless ← defeq1 (add x zero) x do fail    -- isDefEq on concrete exprs
    unless ← defeq2 (add y (succ x)) (succ (add y x)) do fail
  | ... (24 cases)
  | _ => return false
  return true
```

### Chaining plan

1. `getEnv` → `getEnv.WF` lemma (already exists)
2. `unless v.safety == .safe do return false` → `isDefEq.WF` for boolean equality
3. `match v.name with` → handle each case (24 cases)
4. Each case: `env.contains` → `checkName.WF`; `v.levelParams.isEmpty` → `Bool` check;
   `defeq1`/`defeq2` → `isDefEq.WF` with `TrExprS` for concrete expressions
5. `return true/false` → `M.WF.pure` / `M.WF.throw`

### Helper lemmas needed

All `isDefEq` calls are now on concrete expressions. Need `TrExprS` proofs:

| Lemma | Signature |
|-------|-----------|
| `trExprS_const` | `c.env.constants n = some ci → c.TrExprS (.const n ls) (.const n ls)` |
| `trExprS_nat` | `c.TrExprS q(Nat) (.const ``Nat [])` |
| `trExprS_nat_arrow_nat` | `c.TrExprS q(Nat → Nat) (.const ``Nat [] .arrow .const ``Nat [])` |

### `PrimitiveResult` for `allow = true`

- `safe`: from first `unless` — if `v.safety != .safe`, function returns `false`
- `no_level_params`: from `v.levelParams.isEmpty` check
- `preserves`: `v.name ∈ Environment.primitives` (all 24 named cases are primitives)

## Files

| File | Action |
|------|--------|
| `Lean4Lean/Verify/Environment/Boundaries.lean` | Revert to `sorry`, rewrite with `M.WF.bind` |

No changes needed to `Primitive.lean` — `isDefEq v.type` removal already done.

## Important
- Only modify `Boundaries.lean` in `Lean4Lean/Verify/`
- Do NOT add axioms
- Build must pass
- Restore original `preserves` field (don't weaken to `True`)
