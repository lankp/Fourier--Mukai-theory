# Verification run

Written by `scripts/verify_all.sh --spaces-only`; do not edit by hand.
Procedure: [`VERIFICATION.md`](VERIFICATION.md), "End-to-end run".

Commit `d85674764a73a886c478cbbadf9148355df7b22e`, 2026-12-01T08:45:18Z.
Partial run (`--spaces-only`): FourierMukai, WeakApprox and SpacesVerified not built or audited.

| step | result | details |
|---|---|---|
| 1 | PASS | commit `d856747`, leanprover/lean4:v4.35.0, Stacks `f56a316`, 0 modified file(s) |
| 2 | PASS | Spaces: exit 0, 0 error(s), 16168 jobs |
| 3 | PASS | Spaces/Audit.lean: 1367 declarations, 0 outside the three axioms, 0 sorryAx |
| 4 | PASS | --spaces: identical |
| 5 | PASS | scan: 0 forbidden construct(s) |
| 6 | FAIL | inputs: 174 propositions, 171 proved, 2 open, 1 unaccounted |
| 7 | PASS | check_docs.py: ok; progress.py: ok; deviations.py: ok; todo.py: ok |

## Revisions

```
commit d85674764a73a886c478cbbadf9148355df7b22e (tracked files modified: 0)
date 2026-12-01T08:45:18Z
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
## open: 2
  theorem_1_7SpacesStatement (Spaces/Elliptic/Statement.lean:52) — open, listed at results/COVERAGE.md:55
  MonoidalShiftStatement (Spaces/Mates/DeltaMonoidal.lean:204) — open, listed at results/COVERAGE.md:70
## unaccounted: 1
  Proposition68Statement (Spaces/Dbcoh/Proposition68.lean:60) — neither proved nor listed as open (only conditional proofs, e.g. proposition_6_8 (Spaces/Dbcoh/Converse.lean:280))
inputs: 174 propositions, 171 proved, 2 open, 1 unaccounted
```
