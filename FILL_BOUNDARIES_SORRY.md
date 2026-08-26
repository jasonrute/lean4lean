# Next step: Fill the match cases in checkPrimitiveDef.WF

**File**: `Lean4Lean/Verify/Environment/Boundaries.lean` (line 57)

## Current state

```lean
    -- The rest of checkPrimitiveDef (match on v.name) is factored out; filled below
    sorry
```

The proof has these helpers already defined:
- `PrimitiveResult.false` / `PrimitiveResult.true`
- `allPrimitiveNames` / `mem_primitives_allPrimitiveNames`

## What to do

Fill the `sorry` with a `match v.name with` on the 25 primitive names. For each case:

```lean
    match v.name with
    | ``Nat.add =>
      refine ⟨?_, ?_, ?_⟩
      · -- safe: already have h_safety at top
        exact fun _ => h_safety
      · -- no_level_params: from v.levelParams.isEmpty check in kernel
        -- checkPrimitiveDef does `unless env.contains ``Nat && v.levelParams.isEmpty do fail`
        -- we need to extract that v.levelParams = [] from the match result
        sorry
      · -- preserves: use mem_primitives_allPrimitiveNames
        exact fun _ => mem_primitives_allPrimitiveNames ``Nat.add (by simp [allPrimitiveNames])
    | ``Nat.pred => ...
    ... (23 more cases)
    | _ =>
      -- non-primitive name: checkPrimitiveDef returns false
      refine ⟨?_, ?_, ?_⟩
      · exact fun h => False.elim (Bool.noConfusion h)
      · exact fun h => False.elim (Bool.noConfusion h)
      · exact fun h => False.elim (Bool.noConfusion h)
```

### Key insight for `no_level_params`

The kernel code for `Nat.add` does:
```lean
unless env.contains ``Nat && v.levelParams.isEmpty do fail
```
This means `v.levelParams.isEmpty = true`, so `v.levelParams = []`. But we're inside
`M.WF.bind`, so we don't have direct access to this fact. We need to extract it from
the match result -- `h_eq : checkPrimitiveDef.match_5 ... = .ok (a, s'')`.

Two approaches:
1. Use `native_decide` to compute the match result for each concrete `v` (but user
   said to avoid `native_decide`)
2. Prove a lemma that if `checkPrimitiveDef.match_5 name env ... = .ok (true, s'')` then
   `v.levelParams = []` for the named primitives

Approach 2 is the right one. See `TASKS.md` lines 68-76 for the helper lemmas needed
(`trExprS_const`, `trExprS_nat`, `trExprS_nat_arrow_nat`).

### The `≤` and `WF` proofs for `vs'`

The return type is `∃ vs', vs'.toState = s'' ∧ {} ≤ vs' ∧ vs'.WF c ∧ PrimitiveResult ...`.
We need to construct a `vs'`. Use:
```lean
let vs' : VState := { s'' with }
refine ⟨vs', rfl, ?_, ?_, ?_⟩
```

The `{} ≤ vs'` and `vs'.WF c` proofs should follow the pattern from `checkConstantValCore.WF`
(see `TASKS.md` line 34-36): state is unchanged (`s'' = {}` effectively), so the
well-formedness proofs carry through.

## Constraints

- Zero sorries in final code
- Do NOT add axioms
- Do NOT modify `Primitive.lean` (already done)
- Build must pass (`lake build`)
