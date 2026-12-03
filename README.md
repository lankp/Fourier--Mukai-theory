# Relative Fourier–Mukai theory for algebraic spaces, in Lean 4

**Goal.** Formalize, in Lean 4, the paper

> **GL26**: Elías Guisado Villalgordo and Pat Lank, *Relative Fourier–Mukai theory for
> algebraic spaces*, arXiv:2609.01298

as stated, over algebraic spaces.

597 Lean modules, about 135 000 lines, no `sorry`.  Every result depends only on the axioms
`propext`, `Classical.choice`, `Quot.sound`.

## Dependencies

Only two:

* [Mathlib](https://github.com/leanprover-community/mathlib4) (`v4.35.0`);
* the [AxiomMath formalization of the Stacks Project](https://github.com/AxiomMath/Stacks)
  (commit `f56a316`).

Everything else is proved here.  Nothing is assumed: no result of any other paper is taken as
a hypothesis ([`results/STACKS_POLICY.md`](results/STACKS_POLICY.md)).

## Status of GL26

Every numbered result of GL26 is formalized; the one item left on the to-do list is the paper's
open Question 1.1.  Where a Lean statement or proof differs from the paper, the docstring
of the result says how (a paragraph starting `Deviation (statement):`, `Deviation (proof):` or
`Deviation (stronger):`)
([`results/TODO.md`](results/TODO.md)); the result-by-result table is
[`results/COVERAGE.md`](results/COVERAGE.md).

| Section | Status |
|---|---|
| §2 Preliminaries | **done** as far as GL26 uses it.  Recorded as not formalized (in the docstrings and in [`results/COVERAGE.md`](results/COVERAGE.md)): the finite Tor dimension clauses of Lemmas 2.21, 2.23 (first part), 2.24, which GL26 does not use, and in Lemma 2.13 the compatibility of the monoidal constraints with shifts (stated, checked on complexes) |
| §3 Characterization of perfectness | **done** (Lemmas 3.1–3.9, Proposition 3.12) |
| §4 Relatively perfect complexes | **done** (Lemmas 4.3, 4.4, Propositions 4.5, 4.6, Corollary 4.7, Theorem 4.8) |
| §5 Relatively quasi-perfect complexes | done (unconditional): Lemmas 5.3, 5.4, 5.7, 5.9–5.11, 5.13–5.15, Propositions 5.6, 5.12, 5.16, Theorem 5.18 |
| §6 Properness and base change | done (unconditional): Lemmas 6.1, 6.5 (Noetherian schemes, as stated), 6.7, 6.10–6.14, Propositions 6.2, 6.8, 6.15, Theorem 6.16, Corollary 6.18, and Theorems 1.3, 1.5, Corollary 1.4 |
| §7 Mates in geometry | **done**; Lemmas 7.4–7.10 in any 2-category and in the 2-category of triangulated categories |
| §8 Derived reflexivity | done, unconditional: Definition 8.1, Lemmas 8.3 and 8.5 |
| §9 Base change for adjoints | done: Lemmas 9.1, 9.2, 9.5, Corollary 9.4, and Propositions 9.3, 9.6 with the paper's hypotheses (unconditional) |
| §10 Full faithfulness and equivalences | **done** (unconditional): Lemmas 10.1, 10.2, 10.9, Propositions 10.5, 10.11, 10.12, Theorem 10.13 |
| §11 Elliptic fibrations | done (unconditional): Lemma 11.1, Proposition 11.4, Theorem 1.7 (with an example: `y² = x³ − x` over `Spec ℚ`) |
| §12 Openness of loci | **done** (unconditional): Lemma 12.2, Theorem 12.3, Corollaries 12.4, 12.5, Proposition 12.8, Theorem 12.9 |
| Appendix A | **done** |
| Appendices B, C | **done**: in any 2-category and in the 2-category of triangulated categories |
| Main theorems 1.2, 1.3, 1.5, 1.6, 1.7 | **done** (unconditional) |

"Done" means: proved over algebraic spaces from the two dependencies only, with the statement
as printed in the manuscripts and along their route (`CLAUDE.md`, hard rule 3).  Where a Lean
result is more general than printed, the printed statement has its own declaration and the
general form is a tagged variant.  The results still open are listed in
[`results/TODO.md`](results/TODO.md).

## Also formalized along the way

The master list of results formalized from the literature beyond GL26.  Nothing is assumed
except the dependencies: whatever a proof needs that they lack is proved in this repository.

* **LP26**, Pat Lank and Bregje Pauwels, *Gluing weak approximability along recollements*:
  complete, over algebraic spaces (Theorem 1.1, §5, Corollary 1.2).  Snapshot: tag
  `lp26-complete`.
* **Neeman**: Theorem 5.1 of *The Grothendieck duality theorem via Bousfield's techniques and
  Brown representability* (1996), both directions; from *An improvement on the base-change
  theorem and the functor `f^!`* (arXiv:1406.7599), for algebraic spaces and only what GL26
  needs: the maps `χ`, `σ`; base change for `f^×` along open and étale maps (Stacks 0A9C, 0A9P
  for spaces; Neeman 5.19/5.20, with Lemma 5.20 (i) on all of `D_qc` for flat base change); the open perfect locus of a
  pseudo-coherent complex (Lemma 5.14; Stacks 0BYP); independence of `f^!` from the compactification
  (Construction 9.4); `ρ(f,g)` on `D^+`; and, for Noetherian algebraic spaces, Lemmas 6.2, 6.5 (ii)
  (for `v = id`), 6.9 (over an affine base, with free modules), Theorem 6.10 (its coproduct and
  base change clauses, for `v` flat and locally of finite presentation), Propositions 9.12 (i),
  11.13 (i) and 13.11, which give the finite tor-dimension clauses of GL26 Lemmas 2.21, 2.23 and
  2.24 (`SpacesVerified/Duality/TorLocus/`).
* **Lank 2026c**, Proposition 1.4: for `s` separated étale, `Ls^*` is essentially dense.
* **Stacks Project results not in AxiomMath for algebraic spaces**: Tag 068W (perfectness from
  the fibres), Tag 08J9 (tensor–hom), the tensor product of pseudo-coherent complexes on a
  Noetherian space (09J9), 0FPV in the derived tensor structure (perfect complexes are
  dualizable), 0A9C and 0A9P (base change for `f^×` across open immersions), 0FWI (`t^! ≅ Lt^*` for `t` étale), 07UB for
  complexes (`D^+_coh` and `D^b_coh` are preserved by flat pullback and descend along étale charts),
  068B/069C (finite tor-dimension of a morphism is perfectness), 068D (cancelling a smooth
  morphism), 042S with 069D (perfectness on the open image of a flat morphism of finite
  presentation), 0E9U (flat base change for `f^!` on `D^+`), 0EMV (the residue field of a point of
  a quasi-separated space).
* **Canonaco–Haesemeyer–Neeman–Stellari**, Theorem B, in the form GL26 Remark 2.6 uses it: for
  Noetherian algebraic spaces, an equivalence of `D_qc` restricts to equivalences of `D^-_coh`,
  `D^b_coh` and `Perf`; proved directly (`Spaces/Equivalences/`): `D^-_coh` is Neeman's `𝒯^-_c`
  for the preferred class (LP26 Lemma 5.9, GL26 Lemma A.9), `D^b_coh` is cut out in `D^-_coh` by
  Hom-vanishing (GL26 Lemma 6.1), and `Perf` in `D^b_coh` as the homologically finite objects
  (Stacks 09MB, GL26 Proposition 3.12).
* **Doctrinal adjunction** (Kelly), the 2-cell half: the mate of a monoidal natural
  transformation between strong monoidal composites is monoidal for the lax structures of the
  right adjoints (`Spaces/BaseChangeAdjoints/MonoidalMate.lean`).
* **Avramov–Iyengar–Lipman**, *Reflexivity and rigidity for complexes, II*, Proposition 1.3.3,
  in the form GL26 Lemma 8.3 uses it, on a Noetherian algebraic space: an isomorphism
  `E ≅ R𝓗om(R𝓗om(E, A), A)` makes `E` derived `A`-reflexive
  (`SpacesVerified/Reflexive/Lemma83.lean`).
* **Seidel–Thomas**, *Braid group actions on derived categories of coherent sheaves*,
  Definition 2.9 and Proposition 2.10: the twist along a spherical object is an equivalence
  (`FourierMukai/SphericalTwist/`, Mathlib only), for a pretriangulated category without a ground
  field, the twist given with its triangles and a right adjoint, their condition (K4) replaced
  by its consequence `E^⊥ ⊆ ^⊥E`, and of (K2) only the part on `Hom^*(E, F)`; proved through the
  spanning class `{E[n]} ∪ E^⊥` (Bridgeland); their `k`-linear form is a corollary.
* The splitting of a bounded complex over a semisimple heart: in `D(𝒜)`, a bounded object whose
  cohomology objects are finite sums of `O` is a finite sum of shifts of `O` when
  `Hom(O, O[k]) = 0` for `k ≥ 2` (`Spaces/Elliptic/DerivedSplitting.lean`, Mathlib only).
* A derived Nakayama lemma for complexes with finitely generated, possibly unbounded
  cohomology (the lemma GL26 cites from Iyengar–Lipman–Neeman).
* Kelly–Street: the double categories of adjunctions and their isomorphism by mates.

## Checking

A result counts as proved after seven checks: it compiles, no error, no `sorryAx`, only the
three axioms above, the proof is read, its hypotheses are shown satisfiable, and the whole
project builds.  Headline statements are pinned, so a weakened statement fails:

```bash
scripts/check_statements.sh              # 23 results (Mathlib only)
scripts/check_statements.sh --spaces     # 13 results (algebraic spaces)
scripts/check_statements.sh --verified   # 595 results (unconditional)
```

The whole tree is checked at once by `scripts/verify_all.sh` (the five libraries rebuilt, axiom
audits, pinned statements, a scan for forbidden constructs, every input and statement proved or
listed as open, generated documents).  Last run: all steps pass on commit `f9422d0`
([`results/VERIFICATION_RUN.md`](results/VERIFICATION_RUN.md)).

Details: [`results/VERIFICATION.md`](results/VERIFICATION.md).

## Building

Lean and Mathlib `v4.35.0`; AxiomMath/Stacks at `f56a316`.

```bash
lake exe cache get          # Mathlib
lake build                  # FourierMukai, WeakApprox (no AxiomMath)
lake build Spaces           # algebraic spaces (~6 700 AxiomMath modules, more than an hour the first time)
lake build SpacesVerified   # unconditional forms (~14 700 AxiomMath modules, ~12 h, 16 GB + 16 GB swap)
```

## Layout

| path | contents |
|---|---|
| `WeakApprox/` | LP26 §§2–4 and Theorem 1.1 |
| `Spaces/` | algebraic spaces on AxiomMath's definitions: LP26 (`LP26/`); GL26 statements (`Statements/`), §2 (`Conservative/`, `Points/`, `InternalHom/`, `Mates/`, `Duality/`, `Kernels/`, `Equivalences/`), §3 (`Perfectness/`, `PerfectLocality/`), §4 (`RelPerfect/`), §5 (`QuasiPerfect/`, `QuasiPerfectRest/`, `BoxGeneration/`), §6 (`Properness/`, `Dbcoh/`), §8 (`Reflexive/`), §9 (`BaseChange/`, `BaseChangeAdjoints/`), §10 (`DescentAscent/`), §11 (`Elliptic/`), §12 (`Openness/`, `Locus/`), Appendix A (`Supported/`, `AppendixA/`) |
| `SpacesVerified/` | the `Spaces` results with every AxiomMath input discharged, and what needs the full AxiomMath build (duality: `Duality/`, `PerfectLocus/`) |
| `FourierMukai/` | categorical results (`Prelim/`: mates, the 2-category of triangulated categories, Appendices B and C; `SphericalTwist/`) and the older affine and interface layers |
| `manuscripts/` | the manuscripts of GL26 and LP26 (TeX), the reference for every statement |
| `results/` | coverage, to-dos, deviations from the papers (`DEVIATIONS.md`, with replacement LaTeX in `deviations/`), verification; `archive/` holds earlier reports |

## How the work is produced

By AI agents, checked before anything is merged: a coordinating Claude Code session splits the
work into waves, worker sessions prove each task on its own branch, and the coordinator
re-runs the checks and reads each statement against the paper before merging into
`formalization` ([`results/SWARM.md`](results/SWARM.md)).  Each difference from the paper is recorded
in the docstring of the result.  Mistakes, including the agents',
are recorded in the commit messages.

## Licence

Apache 2.0; see [`LICENSE`](LICENSE).
