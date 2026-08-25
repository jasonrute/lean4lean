# Branch Situation (as of 2026-08-22)

## Approach: lean-inductive-models fragment

The project implements a verified kernel for the "lean-inductive-models fragment" --
Lean without user-defined inductive types. `Eq` is handled as a primitive definition.

## Branches in lean4lean repo

| Branch | HEAD | Description |
|--------|------|-------------|
| `master` | e0e3f6b | Main branch |
| `task/T-Ind` | 651d294 | **Working branch** — will be reverted to task/T7-prep |
| `task/T7-prep` | 3a0cd7e | T4 + T5 + T7 prerequisites (baseline for revert) |
| `task/T7-arena-integration` | 7a756fd | T7 arena integration (no T-Ind) |

## Branch structure

```
task/T-Ind (current working branch)
  ├── based on task/T7-prep (3a0cd7e)
  │     ├── based on completed T4 (eba8968)
  │     ├── T5 (bf1acce)
  │     └── T7 prereqs (00ca96e)
  ├── 218c4eb T-Ind: fill inductive type support ← TO BE REVERTED
  └── 651d294 fix: update downstream proofs for AddInduct constructors ← TO BE REVERTED

After revert, task/T-Ind will match task/T7-prep exactly.

## What's on each branch

### task/T-Ind (working branch, to be reverted)

- T4 (TrProj): DONE (eba8968)
- T5 (Kernel tests): DONE (bf1acce)
- T7 prereqs: DONE (00ca96e)
- T-Ind (inductive support): TO BE REVERTED — not needed for fragment
- T-QC (`checkPrimitiveDef.WF`): NOT DONE — `sorry` in Boundaries.lean:31

### task/T7-prep (baseline)

- T4 (TrProj): DONE
- T5 (Kernel tests): DONE  
- T7 prereqs: DONE
- `inductDecl` case in `addDecl.WF`: `sorry` (will remain)

### task/T7-arena-integration

- T7 arena integration: DONE
- No T-Ind changes (clean baseline)

## Open questions

1. Should we revert T-Ind now, or leave it for a separate cleanup commit?
2. Is `task/T-Ind` the intended final branch, or should we switch to `task/T7-arena-integration`?
   (Note: TASKS.md still references `task/T7-arena-integration` but the working branch is `task/T-Ind`.)
3. Where does T-Ind_REVIEW.md belong — was it meant to be in lean4lean or lean4lean-model?
