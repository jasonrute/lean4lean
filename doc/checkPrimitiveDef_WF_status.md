# `checkPrimitiveDef.WF` Proof Status

## Goal
Prove `checkPrimitiveDef.WF` in `Lean4Lean/Verify/Environment/Boundaries.lean:31`.

The theorem states that `Environment.checkPrimitiveDef v` (a `TypeChecker.M Bool` computation) satisfies the `WF` property with postcondition `allow = true → PrimitiveResult (ves.venv .safe) v allow`.

## Current State

### What compiles
- The `if_neg hcond` branch (returns `false`, postcondition vacuously true) — DONE
- The `anonymous` and `num` cases — DONE (return `false`)
- The `str n s` unrecognized case — DONE (returns `false`)
- The `str n s` recognized-name cases — PARTIAL (structure compiles, `isDefEq`/`defeq` parts are `sorry`)

### Remaining `sorry` locations

All 18 recognized-name cases have the same structure:
1. `env.contains` check — handled
2. `v.levelParams.isEmpty` check — handled
3. `isDefEq v.type q(...)` — **NOT HANDLED** (needs `isDefEq.WF` with `TrExprS` proofs)
4. `defeq1`/`defeq2` checks — **NOT HANDLED** (same issue)
5. `return true` — handled with `M.WF.pure` (but the postcondition `PrimitiveResult` is `sorry`)

Additionally, the `PrimitiveResult` proof (the postcondition for `allow = true`) is `sorry` in each case.

## Key Technical Challenges

### 1. `isDefEq.WF` requires `TrExprS` proofs

`TypeChecker.isDefEq.WF` has type:
```lean
(isDefEq e₁ e₂).WF c s Q  -- requires c.TrExprS e₁ e₁' and c.TrExprS e₂ e₂'
```

For `e₁ = v.type` (variable) and `e₂ = q(Nat → Nat → Nat)` (concrete), we need:
- `c.TrExprS v.type ?VExpr1` — cannot construct (v.type is variable)
- `c.TrExprS q(Nat → Nat → Nat) .nat_arrow_nat_arrow_nat` — can construct if we know constants are in env

### 2. `TrExprS` for concrete expressions

For `q(Nat → Nat → Nat) = .forallE "Nat" (.sort .zero) (.forallE "Nat" (.sort .zero) (.sort .zero))`:

Need `TrExprS` for `.sort .zero` → requires `VLevel.ofLevel c.lparams .zero = some .zero`
Need `TrExprS` for `.const ``Nat []` → requires `env.constants ``Nat = some ci`

The `env.constants``Nat` fact comes from `a.contains ``Nat` (where `a` is the environment from `getEnv`).

### 3. `defeq1`/`defeq2` checks

Similar to `isDefEq` — they call `isDefEq` internally and require `TrExprS` proofs.

### 4. `PrimitiveResult` postcondition

For `allow = true`, need to prove:
- `safe`: `v.safety = .safe` — follows from `hcond`
- `no_level_params`: `v.levelParams = []` — follows from `v.levelParams.isEmpty` check (but need to extract this from the `WF` proof)
- `preserves`: vacuously true (recognized primitives are already in `ves.venv .safe`)

## Approach Options

### Option A: Decompose `isDefEq` using `M.WF.bind`

For each recognized name, chain `isDefEq.WF` using `M.WF.bind`:

```lean
have hisDefEq : (isDefEq v.type q(Nat → Nat → Nat)).WF c s' (fun b s'' =>
    b = true → (rest).WF c s'' (fun _ _ => PrimitiveResult ...)) := by
  apply TypeChecker.isDefEq.WF ?he1 ?he2
  -- ?he1 : c.TrExprS v.type ?VExpr1  -- PROBLEM: v.type is variable
  -- ?he2 : c.TrExprS q(Nat → Nat → Nat) .nat_arrow_nat_arrow_nat

refine (hisDefEq.bind fun b s'' h => ?_)
match b with
| true => (rest).WF ...
| false => M.WF.throw
```

The `?he1` is the blocker.

### Option B: Add a new lemma `isDefEq_of_concrete`

Add a lemma in `Boundaries.lean` that proves `isDefEq` is `WF` for concrete expressions without requiring `TrExprS` proofs for the variable side. But this would require modifying the `TypeChecker` layer.

### Option C: Use `M.WF.bind` with `isDefEq` as a black box

Instead of decomposing `isDefEq`, use the fact that `isDefEq` returns `M Bool` and chain it:

```lean
have hisDefEq : (isDefEq v.type q(Nat → Nat → Nat)).WF c s' (fun b s'' =>
    (if b then (rest) else fail).WF c s'' (fun _ _ => PrimitiveResult ...)) := by
  -- Can we prove this without decomposing isDefEq?
  sorry
```

This requires a lemma about `isDefEq` being `WF` for any expressions (not just closed ones).

## Files to Modify

| File | Change |
|------|--------|
| `Lean4Lean/Verify/Environment/Boundaries.lean` | Fill 18 recognized-name cases + `PrimitiveResult` proofs |

## Next Steps

1. **Construct `TrExprS` proofs for concrete expressions** — add helper lemmas in `Boundaries.lean`
2. **Prove `PrimitiveResult` for recognized names** — the `safe` and `preserves` fields are easy; `no_level_params` needs extraction from `h_lparams`
3. **Decompose `isDefEq`/`defeq` checks** — use `M.WF.bind` with `isDefEq.WF` and `TrExprS` proofs
4. **Fill all 18 cases** — mechanical replication of the proof pattern

## Key Lemmas Needed

1. `trExprS_const` — construct `TrExprS` for a kernel constant given `env.constants c = some ci`
2. `trExprS_nat` — construct `TrExprS` for `q(Nat)` → `.nat`
3. `trExprS_nat_arrow` — construct `TrExprS` for `q(Nat → Nat)` → `.nat_arrow_nat`
4. `trExprS_nat_arrow_nat` — construct `TrExprS` for `q(Nat → Nat → Nat)` → `.nat_arrow_nat_arrow_nat`
5. `primitiveResult_true` — construct `PrimitiveResult (ves.venv .safe) v true` for recognized primitives
