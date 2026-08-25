# lean4lean: Post-Fragment Tasks

## Context

The lean4lean-model repo has completed all planned work for the "lean-inductive-models
fragment": Lean without user-defined inductive types. Inductives are eliminated outside
the checker (via `lean-inductive-models`), so `ds` in `model_of_wfHistory_withAxioms`
should never contain `inductDecl` entries. The `induct` case at
`ModelConstruction.lean:422` is unreachable and should be `nomatch`.

This document specifies what changes lean4lean needs to finish the fragment.

---

## Task 1: Prove `checkPrimitiveDef.WF` (Verify/Environment/Boundaries.lean)

**File**: `Lean4Lean/Verify/Environment/Boundaries.lean` (276 lines, ~50 sorries)
**Branch**: `task/T-Ind` (HEAD: `18ede2c`)

**What it verifies**: The kernel's primitive definition recognizer for the 24 built-in
primitives (Nat.add, Nat.pred, Nat.sub, ..., Char.ofNat, String.ofList). These are
the basic operations that remain after eliminating user-defined inductives.

**Current state**: The proof has the right structure (M.WF.bind chaining, following
`checkConstantValCore.WF` pattern) but each of the 25 match cases has 2 sorries each
(`no_level_params` and `preserves` fields, plus the `≤`/`WF` proofs for `vs'`).

**What to do** (see `TASKS.md` lines 29-88 for full plan):

1. Factor the 25 identical match cases into a single helper lemma using the
   `M.WF.bind` chaining pattern
2. Fill `no_level_params`: extract from the `v.levelParams.isEmpty` check that
   already passed in the kernel code
3. Fill `preserves`: all 24 named primitives are in `Environment.primitives`
4. Fill the `≤` and `WF` proofs for `vs'` -- state is unchanged (`s'' = {}`)

**Why this matters**: `checkPrimitiveDef.WF` is the verification boundary for `Eq` and
`Nat` primitives. Without it, the soundness story for the fragment is incomplete.

---

## Task 2: Fill remaining TypeChecker verification lemmas

Independent of the fragment. Needed for the top-level soundness theorem.

| Lemma | File | Line |
|-------|------|------|
| WHNF correctness | `WHNF.lean` | 8 |
| InferType for `.proj` | `InferType.lean` | 391 |
| `tryEtaStructCore` | `IsDefEq.lean` | 227 |
| `isDefEqUnitLike` | `IsDefEq.lean` | 488 |
| Reduction for `.proj` | `Reduce.lean` | 145 |

---

## Task 3: Fix the `induct` case in lean4lean-model

**File**: `lean4lean-model/Lean4LeanModel/ModelConstruction.lean:422`

**Current state**:
```lean
    | «induct» h_wf hadd =>
      -- In the fragment, inductives are not needed. VInductDecl.WF is sorry
      -- in lean4lean, so this case is unreachable in practice.
      sorry
```

**What to do**: Replace with `nomatch`:

```lean
    | «induct» h_wf hadd => nomatch h_wf
```

Since inductives are eliminated outside the checker, `ds` should never contain
`inductDecl` entries. If a well-formed environment somehow contains one, that's
a contradiction. `nomatch h_wf` makes this explicit.

---

## Execution order

```
T1 (checkPrimitiveDef.WF) ──┬──> T2 (TypeChecker lemmas, independent)
                             └──> T3 (nomatch in lean4lean-model)
```

T1 and T3 can be done in parallel. T2 is independent.

---

## What this is NOT

- **NOT** defining `AddInduct` constructors (Task 2/T-Ind in old plan) -- inductives
  are eliminated outside the checker, so this is out of scope
- **NOT** proving `addDecl.WF` for `inductDecl` -- same reason
- **NOT** filling the `model_inductive_boundary` -- already deleted in
  `ModelConstructionDebt.lean`

The fragment only needs: basic primitives verified (`checkPrimitiveDef.WF`), TypeChecker
lemmas for soundness, and the unreachable `induct` case marked `nomatch`.
