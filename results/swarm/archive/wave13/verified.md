## Your task: `wave13/verified` (persistent verifier, Opus, high; on the kept full build)

Branch `wave13/verified` from the latest `origin/formalization`.  In priority order, commit each
verified piece as you go:

1. **Lemma 10.1** (`lem:fm_cube_pullback_natural_isomorphism`) unconditional: discharge the
   flat-base-change hypothesis of `lemma_10_1_of_flatBaseChange` (`Spaces/BaseChange/Cube.lean`)
   by AxiomMath's flat base change for algebraic spaces (stated via `TorIndependent`, outside the
   `Spaces` import list), in a new `SpacesVerified/BaseChange.lean`.
2. **Lemma 5.3 (3)** (`lem:quasi-perfect_bounded`, pseudo-coherence for Noetherian `Y`): identify
   AxiomMath's 0D0S model internal Hom complex with `smallEtaleDerivedSheafHom`, then prove claim
   (3) in `SpacesVerified/QuasiPerfect.lean`.
3. **Wave 13 inputs**: as the wave 13 tasks merge (`gl26-properness-perfect`,
   `gl26-dbcoh-preservation`, `gl26-appendix-a`, `gl26-prelim-points`, `gl26-mates-geometry`), the
   orchestrator appends their tagged inputs here; discharge each by the AxiomMath declaration it
   names and give the `SpacesVerified` forms of their headline results.
4. If time allows: **Lemma 3.6** (`lem:61`, Proposition 3.12 (6) ⇒ (1)) by one of the routes in
   your wave 12 report, proving the missing piece (for instance internal-Hom base change along
   `Ri_*` for a point) rather than assuming it.

Statements and proofs: `manuscripts/GL26/main.tex`; any deviation goes in the docstring.  Pin the
new headline declarations in `StatementCheckVerified.lean`; you may re-record the `--verified`
baseline yourself if the drift is additions only.  Seven verification steps.  Push
`wave13/verified` after each verified piece and report (if a derivation in the manuscript is
unclear, send the question; the maintainer answers).

### Item 3, wave 13 inputs (appended 29 Nov, after the merge of properness-perfect, dbcoh-preservation, appendix-a)

Discharge, and give the `SpacesVerified` forms of the headline results:

* `Spaces/Properness/Inputs.lean` (5 inputs: 08IK, 08GK, proper support, coherent ⇒ finite type,
  perfect ⊗ pseudo-coherent): **Lemma 5.7** unconditional (`lemma_5_7_statement` with
  `proposition_3_12_3_1_unconditional`), **Lemma 6.1** (`lemma_6_1`, `lemma_6_1_minus`),
  **Proposition 6.2** ⇒ (`proposition_6_2_mp_of_proposition_3_12`).
* `Spaces/Dbcoh/Inputs.lean` (7 inputs; four overlap with Properness's: use one discharge for
  both): **Lemmas 6.10, 6.12, 6.13**, **Proposition 6.8 (1) ⇒ (2)** (`proposition_6_8_mp`).
* **Lemma A.7** for every quasi-affine `f`: `AppendixA.lemma_A_7_of_conservative` with
  `lemma_3_2_unconditional`.  A.2, A.3, A.8 use only inputs already discharged: their
  `SpacesVerified` forms.

Then item 2's step 5 (an instance of "`f^×𝒪_X` has coherent cohomology"), then item 4 (Lemma 3.6,
by the route of your 22:42 message: go ahead).

### Item 0 (appended 29 Nov): re-record the `--verified` baseline

`wave11/gl26-shriek-calculus` (merged) added 13 pins to `StatementCheckVerified.lean` without
re-recording `results/statement-baseline-verified.txt` (its drift was additions only).  Re-record
it on your build (additions only) with your next push.

### Item 5 (appended 29 Nov, after wave14/gl26-section5-rest part 1–2)

`SpacesVerified` forms of `QuasiPerfectRest.lemma_5_13`, `lemma_5_14`, and `proposition_5_6` with
`lemma_5_4_unconditional`; of `Dbcoh.proposition_6_8_mpr` with `lemma_5_4_unconditional` (its
remaining premise is Theorem 1.3).  No new tagged input (wave 14 removed four duplicates from
`Spaces/Dbcoh/Inputs.lean`: check `SpacesVerified/Dbcoh.lean` still builds after merging).

### Item 6 (appended 29 Nov, after wave13/gl26-mates-geometry)

Discharge `Spaces/Mates/Inputs.lean`: `Tag08IRInput` (`isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent`),
`TorIndependentOfFlatInput` (`torIndependent_of_isFlat_left`), `TorIndependentSymmInput`
(`TorIndependent.symm`), `TorIndependentCompRightInput` (`torIndependent_comp_right_of_isPullback`);
`SpacesVerified` forms of `Mates.lemma_7_19`, `lemma_7_20_*`, `lemma_7_21*`.  If time: Lemma 7.20
(1)⇒(3) (the converse of 08IR, via `TorIndependenceSchemeConverse`, outside the `Spaces` closure).

### Item 7 (appended 29 Nov, after wave14/gl26-section5-ballard)

`SpacesVerified` forms of `QuasiPerfectRest.lemma_5_10` and `lemma_5_11` (no new tagged input;
existing inputs only, all already discharged).

### Item 8 (appended 29 Nov, after wave14/gl26-mates-spaces and gl26-lemma720-converse)

* Discharge `Spaces/Mates/Inputs.lean`'s new `PullTensorAssocInput`
  (`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_associativity`; written with the body of
  `smallEtaleDerivedTensorAssociator`, so an `exact`/defeq step may be needed), and give the
  `SpacesVerified` forms of `lemma_10_2_qc` and its corollaries (`Spaces/BaseChange/Lemma102.lean`,
  with Lemmas 6.11, 10.1 unconditional) and of `lemma_2_13_delta_*`.
* `AffineLipmanStatement`: `results/swarm/archive/wave14/gl26-lemma720-affine-lipman.md`.

### Item 9 (appended 30 Nov, after wave14/perfect-dualizable)

Discharge `Spaces/Mates/Inputs.lean`'s `PullTensorBraidingInput`
(`smallEtaleDerivedPullbackTensorIso_braiding`, `DerivedTensorProduct.braiding` written by its body) and
`TensorHomDiagonalPerfectInput` (`isIso_smallEtaleLeftTensorHomDiagonal_of_isPerfect`, associator by its
body); `SpacesVerified` forms of `exactPairingDqc`, `pullQcBraided`, `prop_5_12_perfect`.

### Item 11 (appended 30 Nov, after wave14/gl26-prop512)

`SpacesVerified` form of `proposition_5_12` (`Spaces/QuasiPerfectRest/Proposition512.lean`), with the
inputs of `lemma_5_11_unconditional` and of item 9 discharged: GL26 Proposition 5.12
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`) unconditional.

### Item 10 (appended 30 Nov, after wave14/gl26-section9-start; first sent by message)

Lemma 9.1 (`lem:base_change_relative_formula`) unconditional, in two steps.
(a) Prove `AffineBaseChange h08F4 h08FA h0E55 f` (`Spaces/BaseChangeAdjoints/UpperTimes.lean`) for `f`
as in GL26 Lemma 9.1 (proper, finitely presented, flat): identify `upperTimesBeta` with AxiomMath's
`quasicoherentDerivedRightAdjointBaseChangeMap` and apply Stacks 0E5I (1).  (b) Once the `gl26-lemma515`
session delivers Lemma 2.23 case (1) on all of `D_qc`, prove `EtaleChartBaseChange` from it and state
`lemma_9_1_unconditional` from `lemma_9_1_of`.  Step (a) first; report it on its own.

### Item 12 (appended 30 Nov, after wave14/gl26-lemma515-p1p2)

Discharge `Spaces/Coherence/Inputs.lean`'s `CoherentPullbackInput`
(`isCoherent_modulePullback_of_hasEtaleLocalProperty`) and `CoherentEtaleChartInput`
(`isCoherent_of_isCoherent_etaleModulePullback_chartToSpace`); `SpacesVerified` forms of
`dplusCoh_pull_of_isFlat`, `dplusCoh_of_pull_chart` and their `D^b_coh` versions (Stacks 07UB, piece P1
of Lemma 5.15).  The `gl26-lemma515` session may do this itself if P5 needs it first.

### Item 13 (appended 30 Nov, after wave14/gl26-section6-rest)

Discharge `Proposition312SomeClosedStatement` (by `Lemma39.proposition_3_12_4someclosed_1_unconditional`),
`Lemma44Statement` and `Proposition312_3_1Statement` in the §6 results of `Spaces/Dbcoh/`; unconditional
forms of `prop_6_15_1`, `lemma_6_14`, `thm_6_16_*_of_one`, `thm_6_16_*_one_iff_six`, `corollary_1_4_mp`
(GL26 Lemma 6.14, Prop 6.15 (1), Thm 6.16 (1)⇒(5) and (1)⇔(6), Cor 1.4 (1)⇒(2)).

### Item 14 (appended 30 Nov, after wave14/gl26-prop512 closed)

`SpacesVerified` forms of `proposition_5_16` and `proposition516Statement_holds`
(`Spaces/QuasiPerfectRest/Proposition516.lean`, `BidualityPush.lean`): GL26 Proposition 5.16
(`prop:ballard_quasi_perfect_involution`) unconditional; together with item 11 (Prop 5.12).

### Item 15 (appended 30 Nov, after wave14/gl26-prop62-converse)

(a) Prove `ClosedPointResidueStatement` (`Spaces/Properness/Theorem13.lean`): every closed point of a
Noetherian algebraic space has a representative `i : Spec k ⟶ X` with `Ri_*𝒪` pseudo-coherent
(Stacks 06QZ, 0H1R, 0H1U: `IsResidualSpaceAt.isClosed_singleton_iff_isClosedImmersion`; then the
argument of `SpacesVerified/Lemma65.lean` `isPseudoCoherent_push_unit`).  With it: Theorem 1.3
(`thm:stacky_all_coincide`) unconditional from `theorem_1_3_of`, then Prop 6.8 ⇐ and Cor 1.4.
(b) Unconditional forms of `theorem_5_18`, `proposition_6_2`, `prop_6_15_2`, `prop_6_15_3`, `thm_6_16`,
`corollary_1_4_snd` (plug `proposition_6_2`, `h312`, `h312c`, `h44`, `h54`); this extends item 13.
(c) Remove the abbrev `Dbcoh.TorIndependentOfIsFlatLeftInput` and the duplicate
`SpacesVerified.torIndependentOfIsFlatLeft` (same statement as `Mates.TorIndependentOfFlatInput`);
tell the orchestrator which pinned line goes, so that the baseline is re-recorded by the orchestrator.

### Item 16 (appended 30 Nov, after wave14/gl26-rel-perfect-locus, first part)

Confirm with the full build the textual renames `RelPerfect.dbqc_of_iso` / `dbqc_unitD` →
`Perfectness.…` in `SpacesVerified/PerfectLocality.lean`, `SpacesVerified/Lemma36Point.lean`, and the single
`QuasiPerfectRest.structureQcObj`; unconditional forms of `corollary_6_18` and `theorem_1_5`
(`Spaces/Dbcoh/Corollary618.lean`, `Theorem15.lean`), with item 13 / 15 (b).

### Item 17 (appended 30 Nov, after wave14/gl26-section8 and gl26-rel-perfect-locus)

(a) Discharge `Reflexive.EtalePullbackSheafHomInput`
(`isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale`) and `Locus.Lemma67Statement` (by
`lemma_6_7_unconditional`); unconditional forms of `lemma_8_3`, `proposition_12_8`; `lemma_8_5` with
`Lemma57Statement` and `lemma_5_3_pseudoCoherentStatement` discharged, leaving `Lemma515Statement` only.
(b) GL26 Lemma 8.3 (2)⇒(1) (`Reflexive.lemma_8_3_twoImpOneStatement`; Avramov–Iyengar–Lipman II,
Prop 1.3.3, to be proved here for algebraic spaces): the route is in the docstring of
`Spaces/Reflexive/Lemma83.lean` (formal part by adjunction; then "a split-mono endomorphism of a
pseudo-coherent object on a quasi-compact space is an isomorphism", through fibres at residue fields).
Lowest priority of the list: nothing else depends on it.

### Item 18 (appended 30 Nov, after wave14/gl26-section12 and gl26-lemma92)

Discharge `Openness.ProperPushforwardMinusCohInput` (`derivedCategoryBMinus_derivedModulePushforward`),
`PullTensorCompInput` (`smallEtaleDerivedPullbackTensorIso_comp`) and, when it lands,
`ClosedPointFiniteTypeStatement` (from the closed-immersion representative of `closedPointResidue`);
unconditional forms of `remark_2_7_dqc` and of the §12 results whose premises are all proved.

Item 17 (b) is done (`lemma_8_3_full_unconditional`, merged 30 Nov).

### Item 19 (30 Nov)

Discharge `FieldDualStatement` first (it is the single premise of `remark_2_6`), then
`ClosedPointFiniteTypeStatement`; unconditional forms of the §10 results and of Remarks 2.6 and
2.7 whose premises are then all proved.
