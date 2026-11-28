## Your task: `wave13/gl26-mates-geometry` (Fable, effort: high)

Goal: GL26 §7 (`Mates in geometry`) beyond what is in `Cat`, and the pseudofunctor lemma it rests
on, over algebraic spaces (AxiomMath theorems as tagged inputs only):

* **Definition 7.7** (`def:mates_double_cat`) and **Lemma 7.8** (`lem:mates_double_cat_iso`): the
  double categories of left and right adjoints in a 2-category and their isomorphism by mates
  (Kelly–Street 2.2), for a general 2-category as in the paper (Mathlib's `Bicategory`/strict
  2-categories and `mateEquiv`; the `Cat` forms of 7.4–7.10 are in `FourierMukai/Prelim/`);
* **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`): `Lf^* ⊣ Rf_*` on `D_qc` of qcqs spaces form an
  adjoint pair of monoidal Δ-pseudofunctors (Lipman 3.6.10), with the comparison maps of Stacks
  0D6D, 0D6E; state the structure you build precisely and say in the docstring how it renders
  Lipman's notion;
* **Lemmas 7.19** (`lem:etale_presen_bc`, étale base change), **7.20**
  (`lem:characterize_tor-independence`) and **7.21** (`lem:tor-independence_and_beta_pasting`)
  over algebraic spaces;
* if time: discharge the flat-base-change hypothesis of Lemma 10.1
  (`Spaces/BaseChange/Cube.lean`, `lemma_10_1_of_flatBaseChange`) from AxiomMath, if its flat base
  change theorem is inside the `Spaces` closure; otherwise report it for `SpacesVerified`.

Reuse `Spaces/BaseChange/`, `Spaces/Functors.lean`, `Spaces/InternalHom/`, `Spaces/Duality/` and
`FourierMukai/Prelim/Mates*.lean`; do not edit them.  Statements and proofs:
`manuscripts/GL26/main.tex`, §2.2 ("Adjoint pseudofunctors") and §7.  Files: `Spaces/Mates/` (new;
own `Inputs.lean`, `NonVacuity.lean`) and, for Definition 7.7 and Lemma 7.8 (no AxiomMath),
`FourierMukai/Prelim/MatesDouble.lean` (new); import lines in `Spaces.lean`, `FourierMukai.lean`,
`Spaces/Audit.lean`, `FourierMukai/Audit.lean`, `scripts/axiommath/spaces-imports.txt`.  Check the
closure first.  Commit verified pieces as you go.  Seven verification steps; `lake build`; `lake
build Spaces`; both statement checks.  No `lake build SpacesVerified`.
