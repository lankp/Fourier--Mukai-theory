## Your task: `wave13/gl26-appendix-a` (Opus, effort: high)

Goal: the open lemmas of GL26 Appendix A (§ "Preferred equivalence classes") over algebraic
spaces (AxiomMath theorems as tagged inputs only):

* **Lemma A.1** (`lem:BNP_weak_version_for_glueing`): for a recollement of triangulated
  categories, as stated (an abstract triangulated statement; reuse `WeakApprox/` and Mathlib's
  recollement / localization API, do not redefine);
* **Lemma A.2** (`lem:support_for_pullback`) and **Lemma A.3** (`lem:support_for_pushforward`):
  `Lf^*` and `Rf_*` respect support along `f⁻¹(Z)`, for `f` a morphism of qcqs spaces and
  `j : U → X` a quasi-compact open immersion;
* **Lemma A.7** (`lem:pullback_compact_generator`): for `f` quasi-affine of qcqs spaces and a
  closed `W` with quasi-compact complement, `Lf^* G` compactly generates `D_qc,f⁻¹(W)(Y)` when
  `G` compactly generates `D_qc,W(X)`;
* **Lemma A.8** (`lem:etale_nbhd_preferred_class`): P.E.C. ascends along an elementary
  distinguished square.

Reuse `Spaces/Supported/` (supported categories, compact generation, preferred classes; Lemma A.9
is proved there) and `Spaces/LP26/Recollement.lean` (Lemma A.6); do not edit them.  Statements
and proofs: `manuscripts/GL26/main.tex`, Appendix A.  Files: `Spaces/AppendixA/` (new; own
`Inputs.lean`, `NonVacuity.lean`), import lines in `Spaces.lean`, `Spaces/Audit.lean`,
`scripts/axiommath/spaces-imports.txt`.  Check the closure first.  Commit verified pieces as you
go.  Seven verification steps; `lake build Spaces`; `scripts/check_statements.sh --spaces`.  No
`lake build SpacesVerified`.
