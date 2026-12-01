# Verification run

Written by `scripts/verify_all.sh`; do not edit by hand.
Procedure: [`VERIFICATION.md`](VERIFICATION.md), "End-to-end run".

Commit `f9422d097160f267ded205ab79810082beee206c`, 2026-12-01T17:36:58Z.

| step | result | details |
|---|---|---|
| 1 | PASS | commit `f9422d0`, leanprover/lean4:v4.35.0, Stacks `f56a316`, 1 modified file(s) |
| 2 | PASS | FourierMukai: exit 0, 0 error(s), 4140 jobs; WeakApprox: exit 0, 0 error(s), 3918 jobs; StatementCheck: exit 0, 0 error(s), 4153 jobs; Spaces: exit 0, 0 error(s), 16238 jobs; SpacesVerified: exit 0, 0 error(s), 28557 jobs |
| 3 | PASS | FourierMukai/Audit.lean: 247 declarations, 0 outside the three axioms, 0 sorryAx; Spaces/Audit.lean: 1454 declarations, 0 outside the three axioms, 0 sorryAx; SpacesVerified pins: 595 declarations, 0 outside the three axioms, 0 sorryAx |
| 4 | PASS | default: identical; --spaces: identical; --verified: identical |
| 5 | PASS | scan: 0 forbidden construct(s) |
| 6 | PASS | inputs: 187 propositions, 186 proved, 1 open, 0 unaccounted |
| 7 | PASS | check_docs.py: ok; progress.py: ok; deviations.py: ok; todo.py: ok |

## Revisions

```
commit f9422d097160f267ded205ab79810082beee206c (tracked files modified: 1)
date 2026-12-01T17:36:58Z
lean-toolchain leanprover/lean4:v4.35.0
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
Lake version 5.0.0-src+eb6cafb (Lean version 4.35.0)
mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679
plausible dfa4f38190d07c37e315953e08b90fe2d95b3c24
LeanSearchClient d6b4c7be5be75ec4917c873ac50c756dc1436372
importGraph a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93
proofwidgets df72b022e558978a1c50264cfc4d7fec86fa8e04
aesop 4a174c490d8707121c4a9290800489f105d85e07
Qq dce0ad79c486cb1fb504af04f953c3466b0c6db8
batteries 66e469188fe07963e5cf666c7d4433f45b8131c5
Cli c24fe6078c630e89b489bffe59b3e20ac30d12c8
Stacks f56a316ddf7a930906d88b78d6f9a2668cffd0cf
```

## Open inputs and statements (step 6)

```
## open: 1
  MonoidalShiftStatement (Spaces/Mates/DeltaMonoidal.lean:218) — open, listed at results/COVERAGE.md:70
## unaccounted: 0
inputs: 187 propositions, 186 proved, 1 open, 0 unaccounted
```
