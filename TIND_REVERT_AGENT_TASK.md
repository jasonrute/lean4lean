# Task: Revert T-Ind in lean4lean

**Repo**: `lean4lean`
**Working directory**: `/Users/jasonrute/Development/leanstral/prove_lean_correct/lean4lean`
**Branch**: `task/T-Ind` (current branch)

## Context

The lean-inductive-models fragment does not include user-defined inductive types. The verification layer currently has code paths for translating inductives (`AddInduct`, `Aligned.induct`, `TrEnv'.induct`, `VInductDecl`, `VEnv.addInduct`) that are dead code for the fragment. This task removes all of that code.

This unblocks the model repo (lean4lean-model) where the `induct` case in `ModelConstruction.lean` is currently `sorry`, waiting for this revert.

## What to remove

### 1. `Theory/VDecl.lean` -- Remove `VInductDecl` and `induct` constructor

**File**: `Lean4Lean/Theory/VDecl.lean`

Remove:
- `VInductDecl` structure (lines 17-20)
- `VDecl.induct` constructor (line 28)

`VDecl` should become:
```lean
inductive VDecl where
  | axiom (_ : VConstVal)
  | def (_ : VDefVal)
  | opaque (_ : VDefVal)
  | example (_ : VDefVal)
  | quot
  | mutualDef (_ : List VDefVal)
```

### 2. `Theory/Inductive.lean` -- Delete the file

**File**: `Lean4Lean/Theory/Inductive.lean`

Delete the entire file. It contains `VInductDecl.allConsts`, `VInductDecl.WF`, and `VEnv.addInduct` -- all of which are now gone from `VDecl`.

### 3. `Verify/Environment/Basic.lean` -- Empty `AddInduct`

**File**: `Lean4Lean/Verify/Environment/Basic.lean`

The `AddInduct` inductive currently has constructors (from the `task/T-Ind-reverted` branch). Empty it:

```lean
inductive AddInduct (m₁ : ConstMap) (env₁ : VEnv) (decl : VInductDecl)
    (m₂ : ConstMap) (env₂ : VEnv) : Prop
  -- TODO
```

Should become:
```lean
inductive AddInduct (m₁ : ConstMap) (env₁ : VEnv) (decl : VInductDecl)
    (m₂ : ConstMap) (env₂ : VEnv) : Prop
```

With only `inductive AddInduct ... : Prop` and no constructors.

Also remove the `AddInduct.to_addInduct` theorem and any code that references `AddInduct` in `Aligned` or `TrEnv'`. Specifically:
- Remove `Aligned.addInduct` lemma (line ~66 in Lemmas.lean)
- Remove `induct` case from `Aligned` inductive
- Remove `induct` case from `TrEnv'` inductive

### 4. `Verify/Environment.lean` -- Remove `inductDecl` case

**File**: `Lean4Lean/Verify/Environment.lean`

Line ~236: remove the `inductDecl` case from the `TrEnv'` match:
```lean
  | inductDecl _ _ _ _ => sorry
```

Should become:
```lean
  -- inductDecl case removed: fragment has no user-defined inductives
```

(Or just remove the line entirely if the match is now exhaustive without it.)

### 5. Check for other references

After making changes, search for any remaining references to `VInductDecl`, `addInduct`, `AddInduct`, `inductDecl`, `Aligned.induct`, or `TrEnv'.induct`:

```bash
grep -rn "VInductDecl\|addInduct\|AddInduct\|inductDecl\|Aligned.induct\|TrEnv'.induct" Lean4Lean/ --include="*.lean"
```

Remove or update any remaining references.

### 6. Build and fix errors

After all changes:

```bash
cd /Users/jasonrute/Development/leanstral/prove_lean_correct/lean4lean
lake build
```

There may be additional errors beyond the `inductDecl` case. Fix them as they appear. The goal is a clean build.

### 7. Induct case in ModelConstruction.lean (lean4lean-model)

**File**: `lean4lean-model/Lean4LeanModel/ModelConstruction.lean:418-422`

After the T-Ind revert, `VDecl` has no `induct` constructor, so the `induct` case in the match becomes unreachable. Replace:

```lean
    | «induct» h_wf hadd =>
      sorry
```

with:

```lean
    | «induct» _ _ => nomatch ‹_›
```

This is in the lean4lean-model repo, not lean4lean. Do this after confirming the lean4lean build passes.

## Constraints

- Do NOT modify `Primitive.lean`
- Do NOT add axioms
- Do NOT touch any `*.md` files
- Do NOT modify `Theory/` files other than `VDecl.lean` (step 1 above) and deleting `Inductive.lean` (step 2)
- Do NOT modify `Verify/Environment/Basic.lean` beyond emptying `AddInduct`
- Commit after completing each major step
- If stuck >30 min, post in scratchpad for help

## Verification

```bash
# Full build after revert
cd /Users/jasonrute/Development/leanstral/prove_lean_correct/lean4lean
lake build

# Then fix ModelConstruction.lean in lean4lean-model
cd /Users/jasonrute/Development/leanstral/prove_lean_correct/lean4lean-model
lake build
```
