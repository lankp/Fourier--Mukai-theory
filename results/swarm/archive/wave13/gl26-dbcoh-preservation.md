## Your task: `wave13/gl26-dbcoh-preservation` (Opus, effort: high)

Goal: GL26 §6's second half over algebraic spaces (AxiomMath theorems as tagged inputs only),
on the integral transforms (`Spaces/IntegralTransform.lean`, `Spaces/Kernels/`) and the
base-change cube (`Spaces/BaseChange/`, `Spaces/Statements/Notions.lean`):

* **Proposition 6.8** (`prop:preservation_of_dbcoh`): the equivalent conditions on a
  pseudo-coherent kernel for `Φ` to preserve `D^b_coh` (manuscript statement), with
  **Lemma 6.12** (`lem:pushforward_coherent_support_is_image`);
* **Lemma 6.10** (`lem:fm_cube_locally_finite_tor_dimension`): each face of the cube is
  tor-independent;
* if time allows: **Lemmas 6.13, 6.14**, **Proposition 6.15**, **Theorem 6.16**, and
  **Corollary 6.18** (`cor:noetherian_base_change_for_relative_perfectness`, stated over spaces in
  `Spaces/Statements/Main.lean` as `corollary_6_18Statement`; prove that `Prop`).

Statements and proofs: `manuscripts/GL26/main.tex`.  Files: `Spaces/Dbcoh/` (new; own
`Inputs.lean`, `NonVacuity.lean`), import lines in `Spaces.lean`, `Spaces/Audit.lean`,
`scripts/axiommath/spaces-imports.txt`.  If an AxiomMath result you need lies outside the
`Spaces` closure, state the conditional form and report it for `SpacesVerified`.  Commit verified
pieces as you go.  Seven verification steps; `lake build Spaces`; `scripts/check_statements.sh
--spaces`.  No `lake build SpacesVerified`.
