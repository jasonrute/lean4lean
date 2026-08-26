# Task: Finish Boundaries.lean proof and unblock the build

**Repo**: `lean4lean`
**Working directory**: `/Users/jasonrute/Development/leanstral/prove_lean_correct/lean4lean`
**Branch**: `task/T-Ind`

## Context

The `checkPrimitiveDef.WF` proof in `Lean4Lean/Verify/Environment/Boundaries.lean` is actively being worked on. A proof structure exists (commits `9080510`, `319ef09`) with helper definitions and partial proof. The build currently fails at two files: `Boundaries.lean` (3 remaining sub-issues) and `Environment.lean` (1 type error).

Once these are fixed, `lake build` should pass.

## File locations

- `Lean4Lean/Verify/Environment/Boundaries.lean` -- the main proof (~278 lines)
- `Lean4Lean/Verify/Environment.lean` -- contains the broken call site at line 72

## Item 1: Fix Environment.lean:72 (1 line)

### What happened

`PrimitiveResult.preserves` was changed from a complex 7-argument forall to a simple `allow = true → Environment.primitives.contains v.name = true`. This broke the call site at `Environment.lean:72` which was passing 6 additional arguments.

### The fix

At `Lean4Lean/Verify/Environment.lean:72`, replace:

```lean
· exact hp.preserves rfl (wf.mono DefinitionSafety.le_safe) wf.tr.wf wf.hasPrimitives
    (hsf.mono (wf.mono hs)) (hci.mono (hmono.trans (wf.mono hs))) hadd
```

with:

```lean
· exact (wf.hasPrimitives.addConst (hnonprim rfl) hadd).addDefEq
```

### Why this works

- `wf.hasPrimitives : VEnv.HasPrimitives venv`
- `hnonprim : ¬ Environment.primitives.contains v.name` (from the pattern match on `checkDefinition.WF`)
- `hadd : venv.addConst v.name ci'.toVConstant = some env'`
- `VEnv.HasPrimitives.addConst` takes `(hnonprim : ¬ Environment.primitives.contains name)` and `(hadd : env.addConst name ci.toVConstant = some env')` and returns `(env'.addDefEq ci.toDefEq).HasPrimitives`
- This is exactly the goal type at line 72

### Verify

```bash
cd /Users/jasonrute/Development/leanstral/prove_lean_correct/lean4lean
lake build Lean4Lean/Verify/Environment.lean
```

---

## Item 2: Fill 20 `h_lp` holes (mechanical)

### What to do

Each of the 20 named primitive cases (`Nat.add`, `Nat.pred`, `Nat.sub`, `Nat.mul`, `Nat.pow`, `Nat.mod`, `Nat.div`, `Nat.gcd`, `Nat.beq`, `Nat.ble`, `Nat.bitwise`, `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft`, `Nat.shiftRight`, `Char.ofNat`, `String.ofList`) has a `h_lp : v.levelParams = []` subgoal.

Fill each `sorry` with a proof that `v.levelParams = []`.

### Key insight

`checkPrimitiveDef` contains an `isEmpty` check on `v.levelParams` before reaching the `match v.name` block. If `v.levelParams` were non-empty, `checkPrimitiveDef` would `fail` (return `.error`), and `h_eq` would not hold.

Since `h_eq : checkPrimitiveDef.match_5 v.name env ... = .ok (true, s'')`, we know the `isEmpty` check passed, so `v.levelParams.isEmpty = true`, hence `v.levelParams = []`.

### Pattern

```lean
| ``Nat.add =>
  have h_mem : Environment.primitives.contains v.name = true :=
    mem_primitives_allPrimitiveNames v.name (by rw [h]; simp [allPrimitiveNames])
  have h_lp : v.levelParams = [] := by
    -- From h_eq, checkPrimitiveDef reached the name match, so isEmpty check passed
    sorry
  cases a with
  | false =>
    refine ⟨vs', h_vs'_toState, .rfl, wf_s', PrimitiveResult.false (ves.venv .safe) v⟩
  | true =>
    refine ⟨vs', h_vs'_toState, .rfl, wf_s',
      PrimitiveResult.true (ves.venv .safe) v (by simpa using h_safety) h_lp h_mem⟩
```

### Approach

For each primitive, use `h_eq` to derive that the `isEmpty` check succeeded. You can `unfold Environment.checkPrimitiveDef` at `h_eq` to see the expanded do-block, then trace through the logic:

1. `checkPrimitiveDef` first checks `v.safety == .safe` (already passed via `h_safety`)
2. Then checks `env.contains v.name && v.levelParams.isEmpty` -- if this fails, returns `.error`
3. Then does `getEnv` and matches on `v.name`

Since `h_eq` says the result is `.ok (true, s'')`, step 2 must have passed, so `v.levelParams.isEmpty = true`.

### Tip

You can write a helper lemma:

```lean
lemma levelParams_empty_of_checkPrimitiveDef_ok {v : DefinitionVal} {a s''}
    (h_eq : Environment.checkPrimitiveDef v = .ok (true, s'')) : v.levelParams = [] := by
  unfold Environment.checkPrimitiveDef at h_eq
  -- split the do-block, analyze the conditions
  sorry
```

Then use this lemma in all 20 cases.

### Verify

```bash
cd /Users/jasonrute/Development/leanstral/prove_lean_correct/lean4lean
lake build Lean4Lean/Verify/Environment/Boundaries.lean
```

---

## Item 3: Prove `h_state_eq' : s'' = {}` (line 60)

### Location

`Lean4Lean/Verify/Environment/Boundaries.lean:60`

```lean
    have h_state_eq' : s'' = ({} : TypeChecker.State) := by
      sorry
```

### What to do

Prove that the TypeChecker state after running `checkPrimitiveDef` is the same as the initial state `{}`. All operations inside `checkPrimitiveDef` are `get*` and `withLocalDecl` which do not modify the mutable state.

### Approach

1. `unfold Environment.checkPrimitiveDef` to see the expanded do-block
2. Observe that every operation is either `getEnv` (read-only) or `withLocalDecl` (stack-based, doesn't modify the core state)
3. The state is only read, never written
4. Therefore `s'' = {}` (the initial state)

Write a lemma if needed:

```lean
lemma checkPrimitiveDef_preserves_state (v : DefinitionVal) (s : TypeChecker.State) :
    (Environment.checkPrimitiveDef v).run s = s := by
  -- or more precisely, the state after running checkPrimitiveDef equals the state before
  sorry
```

Then use it:

```lean
    have h_state_eq' : s'' = ({} : TypeChecker.State) := by
      -- checkPrimitiveDef preserves state, and initial state was {}
      sorry
```

### Verify

```bash
cd /Users/jasonrute/Development/leanstral/prove_lean_correct/lean4lean
lake build Lean4Lean/Verify/Environment/Boundaries.lean
```

---

## Item 4: Catch-all `_` case with `a=true` (line 273)

### Location

`Lean4Lean/Verify/Environment/Boundaries.lean:265-273`

```lean
    | _ =>
      match h_a : a with
      | false =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s', PrimitiveResult.false (ves.venv .safe) v⟩
      | true =>
        -- v.name is not one of the 24 named primitives, so checkPrimitiveDef returns false
        -- But a = true, contradiction.
        sorry
```

### What to do

When `v.name` is not in `allPrimitiveNames` and `a = true`, we have a contradiction. `checkPrimitiveDef` would have returned `.error` (via the `unless env.contains v.name do return false` check), but `h_eq` says it returned `.ok (true, s'')`.

### Approach

1. `unfold Environment.checkPrimitiveDef` at `h_eq`
2. The expanded do-block starts with `unless env.contains v.name do return false`
3. Since `v.name ∉ allPrimitiveNames`, and all primitives are in the environment, `v.name` is not in the environment (or at least not recognized)
4. Therefore `checkPrimitiveDef` returns `.error`, contradicting `h_eq : .ok (true, s'')`

```lean
    | _ =>
      match h_a : a with
      | false =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s', PrimitiveResult.false (ves.venv .safe) v⟩
      | true =>
        unfold Environment.checkPrimitiveDef at h_eq
        -- The do-block starts: unless env.contains v.name do return false
        -- v.name is not in allPrimitiveNames, so env.contains v.name = false
        -- Therefore checkPrimitiveDef returns .error, not .ok
        -- Contradiction with h_eq
        have h_not_mem : ¬ Environment.primitives.contains v.name := by
          intro h_mem
          apply h
          -- need to show v.name ∈ allPrimitiveNames from h_mem
          sorry
        simp [Environment.primitives] at h_not_mem
        -- Now h_eq says .ok (true, s'') but the do-block returns .error
        sorry
```

A simpler approach: use `split` on the `h_eq` after unfolding to get a contradiction:

```lean
    | _ =>
      match h_a : a with
      | false =>
        refine ⟨vs', h_vs'_toState, .rfl, wf_s', PrimitiveResult.false (ves.venv .safe) v⟩
      | true =>
        unfold Environment.checkPrimitiveDef at h_eq
        split at h_eq <;> simp [allPrimitiveNames, Environment.primitives] at h_eq ⊢
        · -- the unless branch: env.contains v.name is false
          -- h_eq becomes .error ... = .ok ..., contradiction
          injection h_eq
        · -- the match branch: v.name matches a primitive
          -- but v.name ∉ allPrimitiveNames, contradiction
          injection h_eq
```

### Verify

```bash
cd /Users/jasonrute/Development/leanstral/prove_lean_correct/lean4lean
lake build Lean4Lean/Verify/Environment/Boundaries.lean
```

---

## After all items

Run the full build to confirm everything compiles:

```bash
cd /Users/jasonrute/Development/leanstral/prove_lean_correct/lean4lean
lake build
```

All 4 items are in `Boundaries.lean` except Item 1 which is in `Environment.lean`. They are independent -- you can do them in any order.

## Constraints

- Do NOT modify `Primitive.lean`
- Do NOT add axioms
- Do NOT touch any `*.md` files (TASKS.md, SOUNDNESS_PLAN.md, etc.)
- Do NOT modify `Theory/` files (they are upstream, complete)
- Do NOT modify `Replay.lean` or `Main.lean` (shared infrastructure)
- Do NOT modify `Verify/Environment/Basic.lean` (shared infrastructure)
- Commit after completing each item
- If stuck >30 min on any item, post in scratchpad for help
