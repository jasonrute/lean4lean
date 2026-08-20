# Task Instructions: lean4lean repo

## Repository state

- **Branch**: `task/T7-arena-integration` (based on completed T4)
- **Toolchain**: v4.30.0
- **Build**: `lake build` succeeds (0 errors, some sorries remain in Theory/ files only)
- **Key constraint**: Do NOT modify kernel code (`Lean4Lean/Verify/`). Only fill sorries and add verification lemmas.
- **T3 DONE**: Model repo (lean4lean-model) sorries filled with `admit`
- **T4 DONE**: TrProj verification lemmas completed
- **T7 IN PROGRESS**: Integration with lean-kernel-arena (branch `task/T7-prep`)

---

## Task T4: Complete TrProj verification lemmas

**Files**: `Lean4Lean/Verify/Typing/Expr.lean`, `Lean4Lean/Verify/Typing/Lemmas.lean`

### 4a. Define `TrProj` (Expr.lean:67)

```lean
def TrProj : ∀ (Γ : List VExpr) (structName : Name) (idx : Nat) (e : VExpr), VExpr → Prop := sorry
```

This definition is currently a `sorry`. It should relate the kernel's `Expr.proj` to the VExpr-level projection. Look at how `TrExprS` handles projections (the `proj` case at line 103) and the `TrExpr` definition (line 105). `TrProj` should capture: given a translated expression `e'` that represents a struct type, and a projection of field `idx` from struct `structName`, the result `e''` is the translated type of that field.

**Approach**: Study the `proj` case in `TrExprS` and the `Expr.proj` kernel constructor. Define `TrProj` as a relation that says: if `TrExprS` holds for the struct expression and the projection is valid, then the result is the field's type.

### 4b. Complete `TrProj` lemmas (Lemmas.lean)

Several `TrProj` lemmas are sorried. Complete at least these:

| Lemma | Line | Description |
|-------|------|-------------|
| `TrProj.weak'` | 558 | Weakening for `TrProj` under context lift |
| `TrProj.weak'_inv` | 639 | Inverse of `weak'` |
| `TrProj.defeqDFC` | 642 | Definitional equality preserves `TrProj` |
| `TrProj.wf` | 810 | Well-formedness of translated projections |
| `TrProj.uniq` | 853 | Uniqueness of `TrProj` |
| `TrProj.instN` | 1156 | `TrProj` under `instN` |
| `TrProj.instL` | 1425 | `TrProj` under `instL` |

Follow the pattern of existing `TrExprS` lemmas in the same file. Each lemma should have a `sorry` replaced with a real proof.

### 4c. Complete `AddInduct` verification lemma (Environment/Basic.lean:106-112)

`AddInduct` is an inductive definition with `-- TODO` and no constructors. Its verification lemma `AddInduct.to_addInduct` is `nomatch H` (line 110-112). Replace with a real proof that `AddInduct m₁ env₁ decl m₂ env₂` implies `env₁.addInduct decl = some env₂`.

Since `AddInduct` has no constructors, any proof of `AddInduct ...` is impossible. So the lemma should be `nomatch H` — which is already the case. **This task may be a no-op.** Confirm that `AddInduct` has no constructors and the `nomatch` proof is correct.

---

## Task T5: Kernel Verification Tests

**File**: `Lean4Lean/Tests/KernelHardening.lean`

This file contains executable regression tests that exercise `Lean4Lean.addDecl` and the
TypeChecker directly against known kernel soundness issues (lean4#14608, lean4#14613,
lean4#14576, lean4#14615, etc.).

1. **Run existing tests**: `lake build Lean4Lean.Tests`
2. **Review each test** and the soundness issues it targets
3. **Document any divergences**: if the kernel accepts something it shouldn't (or rejects something it shouldn't), document it in `SOUNDNESS_FINDINGS.md`
4. **Do NOT modify** the test file or the kernel code

---

## Task T7: Integration with lean-kernel-arena

**Status**: IN PROGRESS

### 7a. Verify T7 prerequisites

Branch `task/T7-prep` should already have T7 prerequisites from `00ca96e` (commit
`T7: add --import flag and arena runner for lean-kernel-arena integration`). Verify
with `git log --oneline`.

### 7b. Build and test

```bash
lake build
scripts/run-arena.sh <test-file.lean>
```

### 7c. Update T7 YAML

The lean-kernel-arena checker YAML at `../lean-kernel-arena/checkers/lean4lean-verified.yaml`
must point at the correct commit. Currently uses `jasonrute/lean4lean` branch `task/T7-prep`.

---

## Workflow

1. Create a new branch: `git checkout -b task/T4` or `git checkout -b task/T5` or `git checkout -b task/T7`
2. Make your changes
3. Build: `lake build` (full) or `lake build Lean4Lean.Verify.Typing.Expr` (for T4 only)
4. Run tests: `lake build Lean4Lean.Tests`
5. Commit with a descriptive message
6. Push and open a PR

## Success criteria

- `lake build` succeeds with 0 sorries in modified files
- `TrProj` is defined (no longer `sorry`)
- `TrProj.*` lemmas are proven
- `AddInduct.to_addInduct` is proven (or confirmed as `nomatch`)
- `lake build Lean4Lean.Tests` passes
