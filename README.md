# Relative Fourier–Mukai theory for algebraic spaces, in Lean 4

A Lean 4 formalization of two papers:

* **LP26**: Pat Lank and Bregje Pauwels, *Gluing weak approximability along
  recollements*, preprint 2026;
* **GL26**: Elías Guisado Villalgordo and Pat Lank, *Relative Fourier–Mukai theory
  for algebraic spaces*, arXiv:2609.01298.

**Goal.** Both papers as stated, over algebraic spaces.  The only external input is the
[AxiomMath formalization of the Stacks Project](https://github.com/AxiomMath/Stacks), a
pinned Lake dependency; everything else is Mathlib or proved here.

397 Lean modules, about 94 000 lines, no `sorry`.  Every result depends only on the axioms
`propext`, `Classical.choice`, `Quot.sound`.

## Status

**LP26 is complete**: every numbered result is proved over algebraic spaces, nothing assumed
beyond AxiomMath/Stacks.  The tag `lp26-complete` (commit `04630ee`, a release on GitHub) is a frozen snapshot of this
state, to cite or extract.

| LP26 | |
|---|---|
| §§2–4, Theorem 1.1 (`thm:glueing_weak_approx`) | proved, with the paper's hypotheses |
| §5 (Definition 5.3, Lemmas 5.5–5.9, Proposition 5.8) | proved over algebraic spaces |
| Corollary 1.2 (`cor:weak_approx_spaces`) | proved for qcqs algebraic spaces: weak and standard weak approximability, coherence for Noetherian `X` |

**GL26** is in progress (59 to-dos).

| GL26 | |
|---|---|
| §2.2 notions: `D_qc`, `D^b_coh`, `Perf`, support, `Lf^* ⊣ Rf_*`, `⊗^L`, `R𝓗om`, `f^×`, `f^!`; Definitions 4.1, 5.1; integral transforms | defined over algebraic spaces |
| Lemmas 2.8, 10.1 (Setup 2.20's hypotheses as used), 2.4, 2.10, 2.11, 2.14, 2.15, 2.16, 2.18, 2.22, 2.25, 2.26, 3.1, 3.2, 3.3, 3.4, 3.6, 3.5, 3.7, 3.8, 4.3, 4.4, 5.4, 5.9, 6.11, 7.12, 7.17, A.4, A.6, A.9; Propositions 4.5, 4.6; Corollary 4.7; Theorem 4.8; 5.3 | proved over algebraic spaces, nothing assumed |
| Lemmas 2.3, 2.5, A.1 | proved (triangulated categories) |
| §7, Appendices B, C (Lemmas 7.2–7.11, 10.2, B.2–B.10, C.1); Definition 7.7, Lemma 7.8 | proved over abstract data, in `Cat` or in a strict 2-category; versions over spaces to do |
| Proved over algebraic spaces, nothing assumed (wave 13) | Lemmas 5.7, 6.1, 6.10, 6.12, 6.13, A.2, A.3, A.7, A.8 (via A.9); Lemmas 5.10, 5.11, 5.13, 5.14 (each compactification), 7.19, 7.21, 7.20 but (1)⇒(3); Propositions 5.6, 6.2 ⇒, 6.8 (1)⇒(2) |
| From one tagged input / conditional | Lemma 2.19 (input discharged generically); Proposition 6.8 (2)⇒(1) from Theorem 1.3, as in the paper |
| Lemma 2.24 | both perfect clauses proved, unconditional (`χ`, `σ`); the finite tor-dimension clause open |
| From tagged inputs | Lemma 10.2 on `D_qc`; Lemma 2.13 (pseudofunctor, adjunction, Δ; monoidal in part) |
| In progress | Lemmas 2.21, 2.23 (Neeman's base change, for spaces); 2.9, 3.9 (chart bridges); 7.20 (1)⇒(3); 5.12, 5.16 |
| Proposition 3.12 | (1)–(6) equivalent, nothing assumed; the closed-point variants ⇒ (1) open (they need Lemma 3.9) |
| Open | Lemmas 2.9 (support equality), 3.9; the main theorems 1.2, 1.3, 1.6, 1.7 (1.2, 1.3, 1.6 already stated over spaces) |

Result by result: [`results/COVERAGE.md`](results/COVERAGE.md); to-do list:
[`results/TODO.md`](results/TODO.md) (generated).

## What is assumed

Only AxiomMath/Stacks.  In the library `Spaces`, each AxiomMath theorem a proof uses is a
hypothesis that copies its statement and names its Stacks tag; the library `SpacesVerified`
replaces each by the theorem itself, so the results are unconditional.  Neeman's Theorem 3.2
(Acta Math. 2024) is not assumed.  Older layers (`FourierMukai/Scheme/`, `FourierMukai/Paper/`)
still carry named hypotheses; their results are not counted as proved
([`results/ASSUMPTIONS.md`](results/ASSUMPTIONS.md),
[`results/STACKS_POLICY.md`](results/STACKS_POLICY.md)).

## Checking

A result counts as proved after seven checks: it compiles, no error, no `sorryAx`, only the
three axioms above, the proof is read, its hypotheses are shown satisfiable, and the whole
project builds.  Headline statements are pinned, so a weakened statement fails:

```bash
scripts/check_statements.sh              # 15 results (Mathlib only)
scripts/check_statements.sh --spaces     # 9 results (algebraic spaces)
scripts/check_statements.sh --verified   # 311 results (unconditional)
```

Details: [`results/VERIFICATION.md`](results/VERIFICATION.md).

## Building

Lean and Mathlib `v4.35.0`; AxiomMath/Stacks at `f56a316`.

```bash
lake exe cache get          # Mathlib
lake build                  # FourierMukai, WeakApprox (no AxiomMath)
lake build Spaces           # algebraic spaces (~4 700 AxiomMath modules, ~1 h the first time)
lake build SpacesVerified   # unconditional forms (~14 700 AxiomMath modules, ~12 h, 16 GB + 16 GB swap)
```

## Layout

| path | contents |
|---|---|
| `WeakApprox/` | LP26 §§2–4 and Theorem 1.1 |
| `Spaces/` | algebraic spaces on AxiomMath's definitions: LP26 (`LP26/`); GL26 statements (`Statements/`), §2 (`Conservative/`, `InternalHom/`, `Duality/`, `Kernels/`), §3 (`Perfectness/`, `PerfectLocality/`), §4 (`RelPerfect/`), §5 (`QuasiPerfect/`, `BoxGeneration/`), §6 (`Properness/`, `Dbcoh/`), Appendix A (`Supported/`, `AppendixA/`), base change |
| `SpacesVerified/` | the `Spaces` results with every AxiomMath input discharged |
| `FourierMukai/` | categorical results (`Prelim/`) and the older affine and interface layers |
| `manuscripts/` | the current manuscripts (TeX and PDF) |
| `results/` | coverage, to-dos, verification, assumptions; `archive/` holds earlier reports |

## How the work is produced

By AI agents, checked before anything is merged: a coordinating Claude Code session splits the
work into waves, worker sessions prove each task on its own branch, and the coordinator
re-runs the checks and reads each statement against the paper before merging into
`formalization` ([`results/SWARM.md`](results/SWARM.md)).  Mistakes, including the agents',
are recorded in the commit messages.

## Licence

Apache 2.0; see [`LICENSE`](LICENSE).
