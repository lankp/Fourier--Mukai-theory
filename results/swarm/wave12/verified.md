## Your task: `wave12/verified` (persistent verifier, Opus, high; on the kept full build)

Branch `wave12/verified` from the latest `origin/formalization`.  In priority order, commit each
verified piece as you go:

1. **Discharge** every new tagged input of `Spaces/Perfectness/Inputs.lean`,
   `Spaces/PerfectLocality/Inputs.lean`, `Spaces/RelPerfect/Inputs.lean` by the AxiomMath
   declaration each names (two of PerfectLocality's fix AxiomMath's index universe to 0: check
   they still discharge); the `SpacesVerified` forms of GL26 Lemmas 3.1, 3.3, 3.5, 3.8, 4.3,
   Proposition 4.6, Corollary 4.7, the proved implications of Proposition 3.12, and the
   separated form of Theorem 4.8.
2. **Lemma 4.4** (`lem:quasi_affine_reflects_boundedness`) for every quasi-affine `f`
   (`Lemma44Statement`): the 081X factorization and `lemma_4_4_of_factorization`, as for your
   `lemma_3_2_unconditional`; then **Proposition 4.5** as stated (`prop_4_5_of_lemma_4_4`).
3. **Proposition 3.12 (4) ⇒ (1)** (`prop:perfectness`), hence (3) ⇒ (1): pointwise bounds on the
   derived fibres give a uniform bound (Stacks 068W).  Route suggested by the wave 12 worker:
   follow AxiomMath's proof of `isPerfect_of_isPseudoCoherent_of_forall_fieldValuedPoint_isZero_homology`
   (`SingleDegreeFreeFieldPoints.lean`) with the ring-level 068W
   (`StacksDraft.Perfect.isPerfect_iff_isPerfect_at_primes_of_isBoundedBelow_and_stalkwise_criteria`)
   in place of 068V, then `isPerfect_iff_fibreUniformlyBoundedBelow`.  This gives **Lemma 3.4**
   as stated and **Lemma 3.6** (`lem:61`), and unblocks GL26 Lemma 5.7.
4. **Lemma 3.7**, converse for perfectness: 068V for spaces with the window from
   `exists_isGE_smallEtaleDerivedTensor_of_isPerfect` and Lemma 3.3.
5. If time allows: **Lemma 2.19** (`lem:quasi_affine_diagonal`), then **Theorem 4.8** as stated
   (`thm_4_8_of_lemma_4_4`).

Statements and proofs: `manuscripts/GL26/main.tex`; any deviation goes in the docstring.  Pin the
new headline declarations in `StatementCheckVerified.lean`; you may re-record the `--verified`
baseline yourself if the drift is additions only.  Seven verification steps.  Push
`wave12/verified` after each verified piece and report (if a derivation in the manuscript is
unclear, send the question; the maintainer answers).
