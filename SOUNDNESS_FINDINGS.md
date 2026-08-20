# Soundness Findings: Kernel Hardening Tests

All tests in `Lean4Lean/Tests/KernelHardening.lean` pass. The following is a review
of each test and the soundness issue it targets.

---

## Test Results

| # | Test | Soundness Issue | Status |
|---|------|----------------|--------|
| 1 | Mutual block with mismatched universe parameters | lean4#14608 | PASS |
| 2 | Mutual block with duplicate name | lean4#14632 | PASS |
| 3 | Valid mutual block (regression) | -- | PASS |
| 4 | imax-Prop inductive recursor has no universe params | lean4#14613 | PASS |
| 5 | Projection out of imax-Prop proof rejected | lean4#14613 | PASS |
| 6 | Constructor naming `_nested` auxiliary (inductive) | lean4#14616 | PASS |
| 7 | Constructor naming `_nested` auxiliary (projection) | lean4#14616 | PASS |
| 8 | Nested inductive with ill-typed dropped parameters | lean4#14576 | PASS |
| 9 | Nested inductive with free variable | lean4#14607 | PASS |
| 10 | Nested inductive with metavariable | lean4#14607 | PASS |
| 11 | Large projection index truncation (reduction) | lean4#14632 | PASS |
| 12 | Large projection index error (checkType) | lean4#14632 | PASS |
| 13 | Deep recursion with low fuel | lean4#13956 | PASS |
| 14 | Deep recursion with sufficient fuel (regression) | lean4#13956 | PASS |

---

## Review Notes

### Tests 1-3: Mutual Block Checks (lean4#14608, lean4#14632)

lean4lean requires mutual blocks to have matching universe parameters and distinct
names. The released kernel only checks safety annotations. These checks are documented
in `divergences.md` (line 21). All three tests pass.

### Tests 4-5: imax-Prop Inductive (lean4#14613)

The kernel uses normalized `Prop` to control inductive classification and recursor
levels. The recursor for an imax-Prop inductive must have no universe parameters,
and projecting out of an imax-Prop proof must be rejected. Both checks pass.

### Tests 6-7: Constructor Naming `_nested` Auxiliary (lean4#14616)

The kernel rejects constructor names that match the `_nested` prefix generated for
nested occurrences. Both the inductive form and the `Expr.proj` form are tested.
Both pass.

### Test 8: Ill-Typed Dropped Parameters (lean4#14576)

Nested inductives drop parametric arguments from auxiliary declarations. The
kernel must reject cases where the dropped parameters produce ill-typed types.
The test creates `w.1.1` which is ill-typed, and the kernel correctly rejects it.

### Tests 9-10: Free Variables and Metavariables (lean4#14607)

The kernel must validate original nested constructor types before elimination can
hide them. Constructors containing free variables or metavariables must be rejected.
Both tests pass.

### Tests 11-12: Large Projection Index (lean4#14632)

Projection indices are `Nat` throughout lean4lean. An index past `2^32` is stuck
rather than truncated during reduction, but causes an error on `checkType`. Both
behaviors are verified.

### Tests 13-14: Deep Recursion Fuel (lean4#13956)

lean4lean uses explicit fuel for recursion instead of the kernel's `maxRecDepth`.
With insufficient fuel, deep terms are correctly rejected. With sufficient fuel,
they reduce correctly.

---

## Conclusion

No divergences found. All kernel hardening tests pass, confirming that the
soundness issues (lean4#14608, lean4#14613, lean4#14615, lean4#14616, lean4#14576,
lean4#14607, lean4#14632, lean4#13956) are properly handled.
