# Task 1: Finish T-Ind Revert in lean4lean

**Repo**: `lean4lean`
**Working directory**: `/Users/jasonrute/Development/leanstral/prove_lean_correct/lean4lean-wt4`
**Branch**: `task/agent4-tind-revert`

## Context

The T-Ind revert was partially completed in a previous session. `Theory/VDecl.lean` and `Theory/Inductive.lean` were cleaned up, but two remaining items in the Verify layer still reference induct types:

1. `Verify/Environment/Basic.lean:101` — `AddInduct` inductive still exists with constructors
2. `Verify/Environment.lean:236` — `inductDecl` match case still has a `sorry`

These must be cleaned up so that the lean4lean-model repo can resolve its remaining `sorry` in `ModelConstruction.lean:419` (the `induct` case).

Read `MULTI_AGENT_SETUP.md` (in this worktree) first for coordination rules.

## Steps

### Step 1: Empty `AddInduct` in Basic.lean

**File**: `Lean4Lean/Verify/Environment/Basic.lean` (line 101)

The `AddInduct` inductive currently has constructors. Replace the entire body:

```lean
inductive AddInduct (m₁ : ConstMap) (env₁ : VEnv) (decl : VInductDecl)
    (m₂ : ConstMap) (env₂ : VEnv) : Prop
```

Should become:

```lean
inductive AddInduct (m₁ : ConstMap) (env₁ : VEnv) (decl : VInductDecl)
    (m₂ : ConstMap) (env₂ : VEnv) : Prop
```

With no constructors — just `inductive AddInduct ... : Prop` and nothing after.

Also remove any code that references `AddInduct` (e.g., `AddInduct.to_addInduct` theorem, or references in `Aligned`/`TrEnv'`). Check for:
- `Aligned.addInduct` lemma
- `Aligned` inductive's `induct` case
- `TrEnv'` inductive's `induct` case

### Step 2: Remove `inductDecl` case from Environment.lean

**File**: `Lean4Lean/Verify/Environment.lean` (line 236)

```lean
  | inductDecl _ _ _ _ => sorry
```

Replace with:

```lean
  -- inductDecl case removed: fragment has no user-defined inductives
```

Or just delete the line if the match is now exhaustive.

### Step 3: Check for remaining references

After making changes, search for any remaining references to `VInductDecl`, `addInduct`, `AddInduct`, `inductDecl`, `Aligned.induct`, or `TrEnv'.induct`:

```bash
grep -rn "VInductDecl\|addInduct\|AddInduct\|inductDecl\|Aligned.induct\|TrEnv'.induct" Lean4Lean/ --include="*.lean"
```

Remove or update any remaining references.

### Step 4: Build and verify

```bash
cd /Users/jasonrute/Development/leanstral/prove_lean_correct/lean4lean-wt4
lake build
```

There may be additional errors. Fix them as they appear. The goal is a clean build.

## Constraints

- Do NOT modify `Primitive.lean`
- Do NOT add axioms
- Do NOT touch any `*.md` files
- Do NOT modify `Theory/` files (VDecl.lean and Inductive.lean are already clean)
- Do NOT modify `Verify/Environment/Basic.lean` beyond emptying `AddInduct`
- Do NOT modify `Verify/Environment.lean` beyond the `inductDecl` case
- Commit after completing each step
- If stuck >30 min, post in scratchpad for help
