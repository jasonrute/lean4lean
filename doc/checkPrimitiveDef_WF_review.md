# `checkPrimitiveDef.WF` Proof Review

## Current state

The proof is in `Lean4Lean/Verify/Environment/Boundaries.lean`. It has a `sorry`.
The latest attempt (uncommitted) uses a direct inspection approach: unfold the computation,
pattern-match on the result, and extract equalities. It's close but has bugs.

## The approach: direct computation inspection

The idea is to avoid `isDefEq.WF` (which requires `TrExprS` inputs) by directly inspecting
the computation result:

```lean
theorem checkPrimitiveDef.WF {env : Environment} {ves : VEnvs} (wf : ves.WF env)
    (v : DefinitionVal) :
    (Environment.checkPrimitiveDef v).WF (.mk' wf .safe v.levelParams) {} fun allow _ =>
      PrimitiveResult (ves.venv .safe) v allow := by
  have h_wf : ({} : VState).WF (.mk' wf .safe v.levelParams) := by
    unfold VContext.mk'
    exact .empty1
  refine fun _ => ?_
  intro a s' h_eq
  unfold Environment.checkPrimitiveDef at h_eq
  by_cases h_safety : (v.safety == .safe) = true
  · rw [if_pos h_safety] at h_eq
    have h_and : a = false ∧ s'.toState = s.toState := by
      simpa [(· >>= ·), ReaderT.bind, StateT.bind, Except.bind, pure] using h_eq
    ...
  · rw [if_neg h_safety] at h_eq
    have h_and : a = false ∧ s'.toState = s.toState := by
      simpa [(· >>= ·), ReaderT.bind, StateT.bind, Except.bind, pure] using h_eq
    ...
```

## Bugs to fix

### Bug 1: `s.toState` does not exist (line 54)

`VState` extends `State` -- it IS a `State`, not a record with a `toState` field.
The final state is `s' : State` (already a `State`).

**Fix**: Replace `s.toState` with `s'` in the `simpa`:

```lean
have h_and : a = false ∧ s' = ({} : State) := by
  simpa [(· >>= ·), ReaderT.bind, StateT.bind, Except.bind, pure] using h_eq
```

### Bug 2: The `h_safety = true` case is wrong

After `rw [if_pos h_safety] at h_eq`, the computation reduces to the `do` block body.
This body contains a `match v.name with ...`. For recognized names it eventually returns
`true`; for unrecognized names it returns `false`. The current proof treats ALL cases as
returning `false`, which is incorrect.

The `simpa` expression `[(· >>= ·), ReaderT.bind, StateT.bind, Except.bind, pure]` should
reduce the computation to `.ok (a, s')`. But it doesn't distinguish between recognized and
unrecognized names.

**Fix**: The proof needs to handle the `match v.name with` by doing case analysis on
`v.name`. For recognized names (where the computation returns `true`), prove
`PrimitiveResult ... true`. For unrecognized names (where it returns `false`), use
`Bool.noConfusion`.

### Bug 3: The `h_safety = false` case is correct

When the safety check fails, the computation returns `false` and the state is unchanged.
The `simpa` approach works here because there's no `match` block.

## Recommended approach: use `M.WF` composition lemmas instead

The direct inspection approach is fragile. The established pattern in `Checker.lean` uses
`M.WF.bind`, `M.WF.throw`, `M.WF.pure`, and `M.WF.liftExcept` to chain through computations.
This is more robust because it decomposes the `do` block into individual steps.

See `checkConstantValCore.WF` (Checker.lean:69-98) for the template.

### Template: `checkConstantValCore.WF`

```lean
theorem checkConstantValCore.WF {env : Environment} {ves : VEnvs} (wf : ves.WF env)
    (ci : ConstantInfo) (allowPrimitive : Bool) (state : TypeChecker.VState := {}) :
    (checkConstantVal env ci.toConstantVal allowPrimitive).WF
      (.mk' wf safety ci.levelParams) state fun _ _ =>
        ∃ ci' : VConstVal, ... := by
  unfold checkConstantVal
  refine (TypeChecker.M.WF.liftExcept
    (checkName.WF (wf.tr (safety := safety)).map_wf ci.name allowPrimitive)).bind
    fun _ _ _ hname => ?_
  refine (TypeChecker.M.WF.liftExcept (Except.WF.trivial _)).bind fun _ _ _ _ => ?_
  refine (TypeChecker.M.WF.liftExcept
    (checkNoMVarNoFVar.WF env ci.name ci.type)).bind fun _ _ _ hclosed => ?_
  ...
```

Key primitives available:

| Primitive | Location |
|-----------|----------|
| `M.WF.bind` | TypeChecker/Basic.lean:282 |
| `M.WF.pure` | TypeChecker/Basic.lean:294 |
| `M.WF.throw` | TypeChecker/Basic.lean:306 |
| `M.WF.liftExcept` | TypeChecker/Basic.lean:328 |
| `M.WF.mono` | TypeChecker/Basic.lean:302 |
| `M.WF.le` | TypeChecker/Basic.lean:308 |
| `isDefEq.WF` | TypeChecker.lean:196-199 |
| `checkType.WF` | TypeChecker.lean:192 |

### Why `M.WF` composition is better

1. Each `unless` check becomes `isDefEq.WF ... >>= fun b => if b then ... else M.WF.throw`
2. State preservation is handled automatically by `M.WF.bind`
3. The postcondition is refined step by step using `M.WF.mono`
4. No need to reason about monad internals (`ReaderT.bind`, `StateT.bind`, etc.)

## The `isDefEq.WF` blocker

`isDefEq.WF` requires `TrExprS e₁ e₁'` and `TrExprS e₂ e₂'` as inputs. For `checkPrimitiveDef`,
`v.type` is a variable, so we can't construct `TrExprS v.type`.

**Options to handle this**:
1. Add a lemma to `Primitive.lean` that extracts `v`'s structure when `checkPrimitiveDef v = true`
2. Use `native_decide` for the concrete `isDefEq` checks (the kernel expressions are concrete)
3. Use `M.WF.le` to weaken the postcondition temporarily, then refine

Option 2 is the simplest: `isDefEq` on concrete kernel expressions is just computation.
`native_decide` can decide it. The only variable is `v.type`, but in each recognized-name
branch we know which concrete type it should match.

## Summary

| Issue | Severity | Fix |
|-------|----------|-----|
| `s.toState` doesn't exist | Bug | Use `s'` directly |
| `h_safety = true` lumps recognized+unrecognized | Bug | Case-split on `v.name` |
| Direct inspection approach is fragile | Design | Use `M.WF` composition lemmas |
| `isDefEq.WF` requires `TrExprS v.type` | Design | Add lemma or use `native_decide` |
