# Verification

What is checked before a result counts as proved, and where each check runs.  The earlier,
longer version of this file (CI history, the Lean 4.33 build paths) is in
[`archive/VERIFICATION-2026-11-26.md`](archive/VERIFICATION-2026-11-26.md).

## Libraries

| library | contents | build | where it runs |
|---|---|---|---|
| default (`FourierMukai`, `WeakApprox`, `StatementCheck`) | categorical results, LP26 §§2–4 and Theorem 1.1, the older affine and interface layers | `lake build` (~4 min with the Mathlib cache) | every session, CI |
| `Spaces` | algebraic spaces on AxiomMath's **definitions** (`scripts/axiommath/spaces-imports.txt`); every AxiomMath theorem used is a tagged hypothesis (`…Input : Prop`, AxiomMath's statement verbatim, with its Stacks tag) | `lake build Spaces` (~4 700 AxiomMath modules; ~1 h the first time) | every session |
| `SpacesVerified` | discharges each tagged hypothesis by the AxiomMath theorem it names, so the `Spaces` results hold with nothing assumed | `lake build SpacesVerified` (~14 600 AxiomMath modules, ~12 h, peak ~25 GB: 16 GB swap, `vm.max_map_count=262144`; the Proj/Chart/Twist cluster with `LEAN_NUM_THREADS=1`) | a dedicated cloud worker per wave (`wave<N>/verified`) |

Toolchain: Lean and Mathlib `v4.35.0`; AxiomMath/Stacks pinned at `f56a316`.  The project
compiles with `autoImplicit = false`, `relaxedAutoImplicit = false`, `maxSynthPendingDepth = 3`.

## The seven checks (CLAUDE.md)

A result is proved only after all of:

1. its module compiles, exit 0;
2. no `error` in the output;
3. no `sorryAx`; the flattened `#print axioms` sets (`Spaces/Audit.lean`, `FourierMukai/Audit.lean`)
   are within `propext`, `Classical.choice`, `Quot.sound`;
4. the statement is read against the manuscript (`manuscripts/`) and the proof is read;
5. **non-vacuity**: every hypothesis-carrying notion is shown satisfiable by an example;
6. the whole project builds;
7. the pinned statements still match (below).

Workers run them on their branch; the orchestrator re-runs 1–3 and 5–7 on the merge (for
`SpacesVerified`, the full build of the persistent verifier is the check of record) and does
step 4 itself.

## Pinned statements

`scripts/check_statements.sh` re-elaborates a file of `#check`s and `#print axioms` and compares
it with a recorded baseline, so a weakened statement or a new axiom fails even when every proof
compiles.  Only the orchestrator re-records a baseline (`--update`), for additions it has checked.

| command | file | baseline | pinned |
|---|---|---|---|
| `scripts/check_statements.sh` | `StatementCheck.lean` | `results/statement-baseline.txt` | 15 |
| `scripts/check_statements.sh --spaces` | `StatementCheckSpaces.lean` | `results/statement-baseline-spaces.txt` | 9 |
| `scripts/check_statements.sh --verified` | `StatementCheckVerified.lean` | `results/statement-baseline-verified.txt` | 383 |

## End-to-end run

`scripts/verify_all.sh` checks a whole commit at once, from a fresh clone on a machine with the
full AxiomMath build, and writes `results/VERIFICATION_RUN.md` (one PASS/FAIL row per step; the
logs stay in `$LOGDIR`).  With `--spaces-only` it skips `FourierMukai`, `WeakApprox` and
`SpacesVerified` (steps 2–4 for `Spaces` only); every session can run that.

1. records the commit, `lean-toolchain`, the Lean and Lake versions and every revision of
   `lake-manifest.json` (Mathlib, AxiomMath/Stacks, ...);
2. builds `FourierMukai`, `WeakApprox`, `StatementCheck`, `Spaces`, `SpacesVerified` from
   scratch: it removes `.lake/build` (all of this repository's oleans, ileans, traces and IR)
   and reuses `.lake/packages` (Mathlib's oleans from `lake exe cache get`, AxiomMath's oleans
   built by Lake at the pinned revision, rebuilt by Lake if a trace does not match);
3. elaborates `FourierMukai/Audit.lean`, `Spaces/Audit.lean` and the `SpacesVerified` pins
   (`StatementCheckVerified.lean`) and checks that every flattened axiom set is within
   `propext`, `Classical.choice`, `Quot.sound`, with no `sorryAx`;
4. regenerates the three statement baselines into `$LOGDIR` (`scripts/check_statements.sh`)
   and requires them identical to `results/statement-baseline*.txt`;
5. scans the sources, outside comments, for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`
   and `set_option` of `autoImplicit`, `relaxedAutoImplicit`, `maxSynthPendingDepth`
   (`scripts/verify_sources.py scan`);
6. checks that every `def …Input : Prop` and `def …Statement : Prop` of `Spaces` is proved,
   unconditionally, by a named declaration of `Spaces` or `SpacesVerified`, or is listed as open
   in `COVERAGE.md`/`TODO.md`, and prints the open ones (`scripts/verify_sources.py inputs`);
7. runs `check_docs.py`, `progress.py --check`, `deviations.py --check` and checks `TODO.md`.

## CI

`ci/ci.yml` mirrors the installed `.github/workflows/ci.yml` (which this repository's GitHub
connection cannot write): `lake build` and `scripts/check_statements.sh` on every push that
touches Lean.  `Spaces` and `SpacesVerified` are too large for CI and are checked as above.
