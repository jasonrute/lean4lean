# Task: Fill checkPrimitiveDef.WF boundary proof

**Repo**: `lean4lean`
**Working directory**: `/Users/jasonrute/Development/leanstral/prove_lean_correct/lean4lean-wt1`
**Branch**: `task/agent1-boundaries` (currently at `task/T-Ind` = `85b3796`)

## Context

The T-Ind revert removed all inductive type support and changed `PrimitiveResult.preserves`
from a simple `Environment.primitives.contains v.name = true` to a complex forall with 7 arguments.
The Boundaries.lean proof was simplified to a single `sorry`.

Read `MULTI_AGENT_SETUP.md` first for coordination rules (commit format, scratchpad, etc.).

You are filling the remaining `sorry` in `checkPrimitiveDef.WF`.

## File to modify

`Lean4Lean/Verify/Environment/Boundaries.lean` (37 lines, single `sorry` at line 35)

## What to prove

```lean
theorem checkPrimitiveDef.WF {env : Environment} {ves : VEnvs} (wf : ves.WF env)
    (v : DefinitionVal) :
    (Environment.checkPrimitiveDef v).WF (.mk' wf .safe v.levelParams) {} fun allow _ =>
      PrimitiveResult (ves.venv .safe) v allow := by
  sorry
```

The goal: prove that `checkPrimitiveDef` is well-formed according to the TypeChecker monad.

## Approach

1. `unfold Environment.checkPrimitiveDef` to see the expanded do-block
2. The computation checks `v.safety == .safe`, then checks `env.contains v.name && v.levelParams.isEmpty`
3. If both pass, it matches on `v.name` against 24 primitive names
4. For each primitive, it returns `.ok (true, s'')`; otherwise `.ok (false, s'')` or `.error`

You need to show that the `WF` predicate holds for this computation. The proof structure from
the earlier 25-match-case version (commit `319ef09`) provides a template:

- Use `M.WF.bind` / `M.WF.pure` to chain the do-block steps
- For each primitive case, use `PrimitiveResult.true` with the appropriate proofs
- For non-primitive names, use `PrimitiveResult.false`

Key lemmas you may need:
- `h_safety : (v.safety == .safe) = true` (from the `by_cases` branch)
- A lemma that `v.levelParams = []` (since `checkPrimitiveDef` checks `isEmpty`)
- `mem_primitives_allPrimitiveNames` for proving `Environment.primitives.contains v.name = true`

The proof that `s'' = {}` (state preservation) is also needed.

## Verification

```bash
cd /Users/jasonrute/Development/leanstral/prove_lean_correct/lean4lean-wt1
lake build Lean4Lean/Verify/Environment/Boundaries.lean
```

Full build:
```bash
lake build
```

## Constraints

- Do NOT modify `Primitive.lean`
- Do NOT add axioms
- Do NOT touch any `*.md` files
- Do NOT modify `Theory/` files
- Do NOT modify `Replay.lean`, `Main.lean`, or shared infrastructure
- Do NOT modify `Verify/Environment/Basic.lean`
- Commit after completing the proof
- If stuck >30 min, post in scratchpad for help
