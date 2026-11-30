## Your task: `wave14/gl26-section5-rest` (Opus, effort: high; warm worker)

Two parts, in order; commit each verified piece as you go.

1. **Clean-up** (`Spaces/Properness/`, `Spaces/Dbcoh/`).  The two wave 13 tasks added the same
   AxiomMath inputs twice (08GK `derivedCategoryBBounded_derivedModulePushforward`, proper support
   `hasProperSupport_toSheaf_of_isProper`, `isFiniteTypeOnSite_of_isCoherentOnSite`,
   `isPseudoCoherent_smallEtaleDerivedTensor_of_isPerfect`) and two renderings of GL26 Lemma 6.1
   (`Properness.lemma_6_1`/`lemma_6_1_minus` and `Dbcoh.Lemma61Statement`).  Keep one input each
   (in `Spaces/Properness/Inputs.lean`), make `Dbcoh` use it, and replace the hypothesis
   `Dbcoh.Lemma61Statement` of `proposition_6_8_mpr` by the proved `Properness` lemma (or prove
   `Lemma61Statement` from it).  No statement of a headline result may weaken; the pinned
   statements must still pass.
2. **GL26 §5, the rest**, over algebraic spaces (AxiomMath theorems as tagged inputs only):
   Lemma 5.10 (`lem:Ballard_relative_perf_implies_dual_is_such`), Lemma 5.11
   (`lem:f-quasi-perfect_via_small_coproducts`), Lemmas 5.13 (`lem:zero_iff_pushforward_zero`),
   5.14 (`lem:upper_shriek_preserves_Dplusqc`), 5.15 (`lem:upper_shriek_coherent_cohomology`),
   Proposition 5.12, Proposition 5.16 (`prop:ballard_quasi_perfect_involution`), Theorem 5.18
   (`thm:adjoint_dqc_for_f-quasi-perfect`) and Proposition 5.6 (`prop:preservation_of_perfect`), in
   the order the manuscript's proofs need.  Reuse `Spaces/Duality/` (`f^×`, `f^!`),
   `Spaces/QuasiPerfect/`, `Spaces/InternalHom/`.  These unblock Proposition 6.2 ⇐ and Theorem 1.3.

Statements and proofs: `manuscripts/GL26/main.tex` §5.  Files: `Spaces/Properness/`, `Spaces/Dbcoh/`
(part 1), `Spaces/QuasiPerfectRest/` (new; own `Inputs.lean`, `NonVacuity.lean`), import lines in
`Spaces.lean`, `Spaces/Audit.lean`, `scripts/axiommath/spaces-imports.txt`.  Check the closure first;
a result outside it is stated in factorized form and reported for `SpacesVerified`.  Seven
verification steps; `lake build Spaces`; both statement checks.  No `lake build SpacesVerified`.

### Next (29 Nov, same session): Lemmas 5.10 and 5.11

Parts 1 and 2 (5.6, 5.13, 5.14 and the clean-up) are merged.  Now, on a new branch
`wave14/gl26-section5-ballard` from the latest formalization:

* **Lemma 5.10** (`lem:Ballard_relative_perf_implies_dual_is_such`): first the tensor-hom
  adjunction isomorphism `R𝓗om(A, R𝓗om(B, C)) ≅ R𝓗om(A ⊗ B, C)` on algebraic spaces (Stacks 08J9;
  from AxiomMath if available, else proved), with Lemma 2.11's bridge and Lemma 5.9.
* **Lemma 5.11** (`lem:f-quasi-perfect_via_small_coproducts`): the adjunction
  `Rf_*(E ⊗ -) ⊣ R𝓗om(E, f^× -)` on `D_qc`, and the missing half of Neeman 1996 Theorem 5.1 (a
  left adjoint between compactly generated categories preserves compacts iff its right adjoint
  preserves coproducts), proved categorically in `FourierMukai/Prelim/` (reuse `Lemma25.lean`).
Files: `Spaces/QuasiPerfectRest/` (new modules), a new module in `FourierMukai/Prelim/` for the
categorical half, root import lines and audits.  Lemma 5.15 waits for Lemma 2.23 (shriek-locality);
Props 5.12, 5.16, Thm 5.18 follow.
