## Your task: `wave13/gl26-prelim-points` (Opus, effort: high)

Goal: the open lemmas of GL26 §2.2 on points, support and diagonals over algebraic spaces
(AxiomMath theorems as tagged inputs only):

* **Lemma 2.8** (`lem:factor_residual_gerbes`): for a decent space `X`, a morphism from a field
  with image `p` represents `p` (Stacks 03BT, 06QZ, 06R0);
* **Lemma 2.9** (`lem:support_is_cohomological_for_finite_type_cohomology`): for Noetherian `X`
  and `E ∈ D_qc(X)` with coherent cohomology, `Supp(E)` is the set of `p` with `Li^* E ≠ 0` for a
  representative `i` of `p`, independently of the representative;
* **Lemma 2.19** (`lem:quasi_affine_diagonal`): every morphism from a quasi-affine scheme to a
  quasi-separated space is quasi-affine (from Lemma 2.18, `lem:quasi-affine_via_diagonal`, already
  proved over spaces; Stacks 03HK, 05W7, 082J).

Reuse the support and point notions already in `Spaces/` (`Spaces/Basic.lean`,
`Spaces/Supported/`, `Spaces/Perfectness/`; grep for `Supp`, `representative`, `residue`); do not
redefine them.  Statements and proofs: `manuscripts/GL26/main.tex`, §2.2.  Files:
`Spaces/Points/` (new; own `Inputs.lean`, `NonVacuity.lean`), import lines in `Spaces.lean`,
`Spaces/Audit.lean`, `scripts/axiommath/spaces-imports.txt`.  Check the closure first (a point
notion outside it, e.g. residual spaces, is reported at once).  Commit verified pieces as you go.
Seven verification steps; `lake build Spaces`; `scripts/check_statements.sh --spaces`.  No `lake
build SpacesVerified`.
