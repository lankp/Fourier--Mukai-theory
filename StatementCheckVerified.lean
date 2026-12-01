/-
Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified

/-!
# Statement check for `SpacesVerified`

The pinned statements of `SpacesVerified`: the tagged AxiomMath inputs of
`Spaces/AxiomMathInputs.lean`, proved by the AxiomMath theorems they name, and the
unconditional consequences.  Checked by `scripts/check_statements.sh --verified` against
`results/statement-baseline-verified.txt`; it needs `lake build SpacesVerified` (the full
AxiomMath build), so it is separate from the `--spaces` check.
-/

@[expose] public section
#check @RelativeFM.SpacesVerified.tag06UQ
#check @RelativeFM.SpacesVerified.tag08F4
#check @RelativeFM.SpacesVerified.tag08F5
#check @RelativeFM.SpacesVerified.tag08FA
#check @RelativeFM.SpacesVerified.Dqc_isTriangulated
#check @RelativeFM.SpacesVerified.tag06LT
#check @RelativeFM.SpacesVerified.isQuasiCompactOfIsIso
#check @RelativeFM.SpacesVerified.universallyClosedOfIsIso
#check @RelativeFM.SpacesVerified.isFlatId
#check @RelativeFM.SpacesVerified.affineQuasiSeparated
#check @RelativeFM.SpacesVerified.setup_hypotheses_satisfiable_unconditional
#check @RelativeFM.SpacesVerified.tag06Z0Exact
#check @RelativeFM.SpacesVerified.tag06Z0Qcoh
#check @RelativeFM.SpacesVerified.tag06Z0
#check @RelativeFM.SpacesVerified.tag07TY
#check @RelativeFM.SpacesVerified.tag021R
#check @RelativeFM.SpacesVerified.lp26_cor_1_2_affine_unconditional
#check @RelativeFM.SpacesVerified.lp26_cor_1_2_affine_int_unconditional
#check @RelativeFM.SpacesVerified.tag08F3
#check @RelativeFM.SpacesVerified.supportTriangulated
#check @RelativeFM.SpacesVerified.supportedDirectSums
#check @RelativeFM.SpacesVerified.tag0AEC
#check @RelativeFM.SpacesVerified.tag0AED
#check @RelativeFM.SpacesVerified.tag0GFD
#check @RelativeFM.SpacesVerified.affineQuasiSeparatedYoneda
#check @RelativeFM.SpacesVerified.containsTerminal
#check @RelativeFM.SpacesVerified.lemma_A_9_unconditional
#check @RelativeFM.SpacesVerified.lemma_A_9_affine_univ_unconditional
#check @RelativeFM.SpacesVerified.compIsoAgree
#check @RelativeFM.SpacesVerified.flatBaseChange
#check @RelativeFM.SpacesVerified.tag08IN
#check @RelativeFM.SpacesVerified.lemma_6_11_unconditional
#check @RelativeFM.SpacesVerified.lemma_10_1_of_flatBaseChange
#check @RelativeFM.SpacesVerified.flatBaseChangePulled
#check @RelativeFM.SpacesVerified.flatBaseChangeLeftQc_of_isFlat
#check @RelativeFM.SpacesVerified.lemma_10_1_unconditional
#check @RelativeFM.SpacesVerified.nonVacuity_lemma_10_1_unconditional
#check @RelativeFM.SpacesVerified.lemma_6_11_id_unconditional
#check @RelativeFM.SpacesVerified.lemma_10_1_id_unconditional
#check @RelativeFM.SpacesVerified.tag0GFI
#check @RelativeFM.SpacesVerified.perfectBoundedAboveSupported
#check @RelativeFM.SpacesVerified.tag09M8
#check @RelativeFM.SpacesVerified.perfectBoundedAbove
#check @RelativeFM.SpacesVerified.tag09MB
#check @RelativeFM.SpacesVerified.tag08FB
#check @RelativeFM.SpacesVerified.tag08FABound
#check @RelativeFM.SpacesVerified.tag0AFJ
#check @RelativeFM.SpacesVerified.perfectPseudoCoherent
#check @RelativeFM.SpacesVerified.tag08FVTwo
#check @RelativeFM.SpacesVerified.pseudoCoherentFromOfIsLE
#check @RelativeFM.SpacesVerified.tag08FU2
#check @RelativeFM.SpacesVerified.perfectQcoh
#check @RelativeFM.SpacesVerified.tag08HP
#check @RelativeFM.SpacesVerified.tag073B
#check @RelativeFM.SpacesVerified.openSubspaceQuasiCompact
#check @RelativeFM.SpacesVerified.tag08IK
#check @RelativeFM.SpacesVerified.tag079Q
#check @RelativeFM.SpacesVerified.tag0A8G
#check @RelativeFM.SpacesVerified.rightAdjointCoproducts
#check @RelativeFM.SpacesVerified.pullbackSupport
#check @RelativeFM.SpacesVerified.pullbackDisjoint
#check @RelativeFM.SpacesVerified.etaleRestrictionSupport
#check @RelativeFM.SpacesVerified.openImmersionCounit
#check @RelativeFM.SpacesVerified.quasiCompactSource
#check @RelativeFM.SpacesVerified.tag073BTwo
#check @RelativeFM.SpacesVerified.compactComplPreimage
#check @RelativeFM.SpacesVerified.perfectPullback
#check @RelativeFM.SpacesVerified.tag08GGUnit
#check @RelativeFM.SpacesVerified.tag08GGCounit
#check @RelativeFM.SpacesVerified.edsTop
#check @RelativeFM.SpacesVerified.supportEmpty
#check @RelativeFM.SpacesVerified.tag09IT
#check @RelativeFM.SpacesVerified.edsOfComplSubset
#check @RelativeFM.SpacesVerified.lemma_5_5_unconditional
#check @RelativeFM.SpacesVerified.lemma_5_5_dqc_unconditional
#check @RelativeFM.SpacesVerified.lemma_5_6_unconditional
#check @RelativeFM.SpacesVerified.lemma_5_6_dqcZ_unconditional
#check @RelativeFM.SpacesVerified.lemma_5_7_unconditional
#check @RelativeFM.SpacesVerified.lemma_5_7_supported_unconditional
#check @RelativeFM.SpacesVerified.lemma_5_9_unconditional
#check @RelativeFM.SpacesVerified.lemma_5_9_minus_noetherian_unconditional
#check @RelativeFM.SpacesVerified.lemma_5_9_bounded_noetherian_unconditional
#check @RelativeFM.SpacesVerified.lemma_5_9_minus_eq_unconditional
#check @RelativeFM.SpacesVerified.lemma_5_9_bounded_eq_unconditional
#check @RelativeFM.SpacesVerified.proposition_5_8_unconditional
#check @RelativeFM.SpacesVerified.corollary_1_2_unconditional
#check @RelativeFM.SpacesVerified.corollary_1_2_dqc_unconditional
#check @RelativeFM.SpacesVerified.lemma_A_4_unconditional
#check @RelativeFM.SpacesVerified.lemma_A_6_unconditional
#check @RelativeFM.SpacesVerified.lemma_A_6_bounded_unconditional
#check @RelativeFM.SpacesVerified.lemma_A_9_preferred_univ_unconditional
#check @RelativeFM.SpacesVerified.nonVacuity_lemma_5_5_unconditional
#check @RelativeFM.SpacesVerified.nonVacuity_lemma_5_6_unconditional
#check @RelativeFM.SpacesVerified.nonVacuity_lemma_5_7_unconditional
#check @RelativeFM.SpacesVerified.nonVacuity_lemma_5_9_unconditional
#check @RelativeFM.SpacesVerified.nonVacuity_lemma_5_9_noetherian_unconditional
#check @RelativeFM.SpacesVerified.proposition_5_8_nonVacuity_unconditional
#check @RelativeFM.SpacesVerified.corollary_1_2_nonVacuity_unconditional
#check @RelativeFM.SpacesVerified.corollary_1_2_int_witness_unconditional
#check @RelativeFM.SpacesVerified.lemma_A_4_nonVacuity_unconditional
#check @RelativeFM.SpacesVerified.lemma_A_6_nonVacuity_unconditional
#check @RelativeFM.SpacesVerified.nonVacuity_detectsBelowUniformly_affine_unconditional
#check @RelativeFM.SpacesVerified.koszulSp_eq_koszul
#check @RelativeFM.SpacesVerified.vanishesWhereUnitSp_eq
#check @RelativeFM.SpacesVerified.unitLocusSieveSp_eq
#check @RelativeFM.SpacesVerified.koszulTorsion
#check @RelativeFM.SpacesVerified.koszulDetection
#check @RelativeFM.SpacesVerified.koszulQcoh
#check @RelativeFM.SpacesVerified.koszulCompact
#check @RelativeFM.SpacesVerified.unitLocusList
#check @RelativeFM.SpacesVerified.koszulRestrict
#check @RelativeFM.SpacesVerified.vanishesWhereUnit
#check @RelativeFM.SpacesVerified.edsOpenQc
#check @RelativeFM.SpacesVerified.edsOpenQs
#check @RelativeFM.SpacesVerified.openCounit
#check @RelativeFM.SpacesVerified.pushforwardQcohDerived
#check @RelativeFM.SpacesVerified.perfectQcohSupported
#check @RelativeFM.SpacesVerified.rangeOpenSubspace
#check @RelativeFM.SpacesVerified.preimageQc
#check @RelativeFM.SpacesVerified.shriekSupport
#check @RelativeFM.SpacesVerified.shriekPerfect
#check @RelativeFM.SpacesVerified.shriekRestrictOpen
#check @RelativeFM.SpacesVerified.tag09IV
#check @RelativeFM.SpacesVerified.supportPullbackEtale
#check @RelativeFM.SpacesVerified.stepInputs
#check @RelativeFM.SpacesVerified.supportedDetectsBelowStatement_unconditional
#check @RelativeFM.SpacesVerified.lemma_A_9_preferred_unconditional
#check @RelativeFM.SpacesVerified.lemma_A_9_detectsBelowUniformly_unconditional
#check @RelativeFM.SpacesVerified.nonVacuity_detectsBelowUniformly_unconditional
#check @RelativeFM.SpacesVerified.nonVacuity_detectsBelowUniformly_affine_general_unconditional
#check @RelativeFM.SpacesVerified.proposition_5_8_standard_unconditional
#check @RelativeFM.SpacesVerified.corollary_1_2_standard_unconditional
#check @RelativeFM.SpacesVerified.proposition_5_8_standard_nonVacuity_unconditional
#check @RelativeFM.SpacesVerified.corollary_1_2_standard_nonVacuity_unconditional
#check @RelativeFM.SpacesVerified.locallySmall_D
#check @RelativeFM.SpacesVerified.locallySmall_dqcZ_unconditional
#check @RelativeFM.SpacesVerified.locallySmall_qcohDerived
#check @RelativeFM.SpacesVerified.theorem_1_1_dqcZ_unconditional
#check @RelativeFM.SpacesVerified.theorem_1_1_dqcZ_nonVacuity_unconditional
#check @RelativeFM.SpacesVerified.theorem_1_1_dqcZ_nonVacuity_affine_unconditional
#check @RelativeFM.SpacesVerified.coherentOfIso
#check @RelativeFM.SpacesVerified.coherentOfIsZero
#check @RelativeFM.SpacesVerified.corollary_1_2_coherent_unconditional
#check @RelativeFM.SpacesVerified.corollary_1_2_coherent_nonVacuity_unconditional
#check @RelativeFM.SpacesVerified.corollary_1_2_coherent_int_unconditional
#check @RelativeFM.SpacesVerified.inPreferredClass_standardTStructure_of_standardWA_unconditional
#check @RelativeFM.SpacesVerified.inPreferredClass_standardTStructure_unconditional
#check @RelativeFM.SpacesVerified.minusC_boundedC_eq_standard_of_standardWA_unconditional
#check @RelativeFM.SpacesVerified.minusC_boundedC_eq_standard_unconditional
#check @RelativeFM.SpacesVerified.flatPullbackExact
#check @RelativeFM.SpacesVerified.flatPullbackSupport
#check @RelativeFM.SpacesVerified.flatOfSmooth
#check @RelativeFM.SpacesVerified.affinePushforwardConservative
#check @RelativeFM.SpacesVerified.lemma_2_14_unconditional
#check @RelativeFM.SpacesVerified.lemma_2_14_isIso_unconditional
#check @RelativeFM.SpacesVerified.lemma_2_15_homology_unconditional
#check @RelativeFM.SpacesVerified.lemma_2_15_unconditional
#check @RelativeFM.SpacesVerified.lemma_2_18_unconditional
#check @RelativeFM.SpacesVerified.lemma_3_2_of_factorization_unconditional
#check @RelativeFM.SpacesVerified.lemma_3_2_unconditional
#check @RelativeFM.SpacesVerified.nonVacuity_faithfullyFlat_unconditional
#check @RelativeFM.SpacesVerified.lemma_3_2_nonVacuity_unconditional
#check @RelativeFM.SpacesVerified.tag0E55
#check @RelativeFM.SpacesVerified.tag04NX
#check @RelativeFM.SpacesVerified.lemma_2_22_unconditional
#check @RelativeFM.SpacesVerified.lemma_2_22_hypotheses_satisfiable_unconditional
#check @RelativeFM.SpacesVerified.tag0CR4
#check @RelativeFM.SpacesVerified.tag0A8A
#check @RelativeFM.SpacesVerified.tag08I3Perfect
#check @RelativeFM.SpacesVerified.internalHomAdj_unconditional
#check @RelativeFM.SpacesVerified.lemma_2_11_unconditional
#check @RelativeFM.SpacesVerified.lemma_2_11_of_isPseudoCoherent_unconditional
#check @RelativeFM.SpacesVerified.lemma_2_16_perfect_qcqs_unconditional
#check @RelativeFM.SpacesVerified.exists_coherator_affine_unconditional
#check @RelativeFM.SpacesVerified.lemma_2_11_nonVacuity_unconditional
#check @RelativeFM.SpacesVerified.tag09JB
#check @RelativeFM.SpacesVerified.tag0GFH
#check @RelativeFM.SpacesVerified.tag0GFIQuasiPerfect
#check @RelativeFM.SpacesVerified.qcohTruncLE
#check @RelativeFM.SpacesVerified.structureSheafQcoh
#check @RelativeFM.SpacesVerified.gl26_lemma_5_9_unconditional
#check @RelativeFM.SpacesVerified.gl26_lemma_5_9_app_unconditional
#check @RelativeFM.SpacesVerified.lemma_5_3_tensor_unconditional
#check @RelativeFM.SpacesVerified.lemma_5_3_bounded_of_bounded_unconditional
#check @RelativeFM.SpacesVerified.lemma_5_3_bounded_unconditional
#check @RelativeFM.SpacesVerified.isCoherentOnSite_homology_smallEtaleDerivedSheafHom
#check @RelativeFM.SpacesVerified.isPseudoCoherent_smallEtaleDerivedSheafHom
#check @RelativeFM.SpacesVerified.lemma_5_3_pseudoCoherent_unconditional
#check @RelativeFM.SpacesVerified.lemma_5_3_dbCoh_unconditional
#check @RelativeFM.SpacesVerified.lemma_5_13_unconditional
#check @RelativeFM.SpacesVerified.lemma_5_14_unconditional
#check @RelativeFM.SpacesVerified.proposition_5_6_unconditional
#check @RelativeFM.SpacesVerified.proposition_6_8_mpr_of_theorem_1_3
#check @RelativeFM.SpacesVerified.upperTimes_id_structureSheaf_coh
#check @RelativeFM.SpacesVerified.lemma_5_3_pseudoCoherent_nonVacuity
#check @RelativeFM.SpacesVerified.properness08IK
#check @RelativeFM.SpacesVerified.properness08GK
#check @RelativeFM.SpacesVerified.properFiniteTypeSupport
#check @RelativeFM.SpacesVerified.coherentFiniteType
#check @RelativeFM.SpacesVerified.perfectTensorPseudoCoherent
#check @RelativeFM.SpacesVerified.gl26_lemma_5_7_unconditional
#check @RelativeFM.SpacesVerified.lemma_6_1_unconditional
#check @RelativeFM.SpacesVerified.lemma_6_1_minus_unconditional
#check @RelativeFM.SpacesVerified.proposition_6_2_mp_unconditional
#check @RelativeFM.SpacesVerified.properNoetherian
#check @RelativeFM.SpacesVerified.tensorIsLE
#check @RelativeFM.SpacesVerified.lemma_6_10_unconditional
#check @RelativeFM.SpacesVerified.lemma_6_12_unconditional
#check @RelativeFM.SpacesVerified.lemma_6_13_unconditional
#check @RelativeFM.SpacesVerified.proposition_6_8_mp_unconditional
#check @RelativeFM.SpacesVerified.lemma_A_2_unconditional
#check @RelativeFM.SpacesVerified.lemma_A_3_unconditional
#check @RelativeFM.SpacesVerified.lemma_A_7_unconditional
#check @RelativeFM.SpacesVerified.lemma_A_8_unconditional
#check @RelativeFM.SpacesVerified.lemma_2_25_unconditional
#check @RelativeFM.SpacesVerified.lemma_2_26_unconditional
#check @RelativeFM.SpacesVerified.etaleBaseChange
#check @RelativeFM.SpacesVerified.lemma_5_4_of_isAffineHom_unconditional
#check @RelativeFM.SpacesVerified.lemma_5_4_of_factorization_unconditional
#check @RelativeFM.SpacesVerified.lemma_5_4_unconditional
#check @RelativeFM.SpacesVerified.exists_isCompactGeneratorQc_unconditional
#check @RelativeFM.SpacesVerified.isIso_sheafHomPullbackMap_of_hasFiniteTorDimension
#check @RelativeFM.SpacesVerified.lemma_2_16_pseudoCoherent_unconditional
#check @RelativeFM.SpacesVerified.lemma_2_16_pseudoCoherent_qcqs_unconditional
#check @RelativeFM.SpacesVerified.lemma_2_16_pseudoCoherent_nonVacuity_unconditional
#check @RelativeFM.SpacesVerified.affinePushforwardLE
#check @RelativeFM.SpacesVerified.pushforwardGE
#check @RelativeFM.SpacesVerified.tag068V
#check @RelativeFM.SpacesVerified.perfectTensorGE
#check @RelativeFM.SpacesVerified.perfectTensorLE
#check @RelativeFM.SpacesVerified.lemma_3_1_unconditional
#check @RelativeFM.SpacesVerified.lemma_3_1_structureSheaf_unconditional
#check @RelativeFM.SpacesVerified.lemma_3_3_unconditional
#check @RelativeFM.SpacesVerified.proposition_3_12_1_2_unconditional
#check @RelativeFM.SpacesVerified.proposition_3_12_2_3_unconditional
#check @RelativeFM.SpacesVerified.proposition_3_12_3_4_unconditional
#check @RelativeFM.SpacesVerified.proposition_3_12_1_5_unconditional
#check @RelativeFM.SpacesVerified.proposition_3_12_5_6_unconditional
#check @RelativeFM.SpacesVerified.isPerfect_iff_fibreUniformlyBoundedBelow_unconditional
#check @RelativeFM.SpacesVerified.lemma_3_4_of_fibreUniformlyBoundedBelow_unconditional
#check @RelativeFM.SpacesVerified.isPerfect_of_isPseudoCoherent_of_isGE_of_forall_fieldValuedPoint
#check @RelativeFM.SpacesVerified.proposition_3_12_4_1_unconditional
#check @RelativeFM.SpacesVerified.proposition_3_12_1_iff_4_unconditional
#check @RelativeFM.SpacesVerified.proposition_3_12_3_1_unconditional
#check @RelativeFM.SpacesVerified.lemma_3_4_unconditional
#check @RelativeFM.SpacesVerified.exists_single_retract_of_not_isZero_homology_of_field
#check @RelativeFM.SpacesVerified.isPerfect_of_isPseudoCoherent_of_isGE_of_forall_fieldValuedPoint_hom
#check @RelativeFM.SpacesVerified.exists_subsingleton_hom_pull_shift_unitD
#check @RelativeFM.SpacesVerified.lemma_3_6_unconditional
#check @RelativeFM.SpacesVerified.proposition_3_12_6_1_unconditional
#check @RelativeFM.SpacesVerified.proposition_3_12_5_1_unconditional
#check @RelativeFM.SpacesVerified.perfectEtaleCovering
#check @RelativeFM.SpacesVerified.pseudoCoherentPullback
#check @RelativeFM.SpacesVerified.tag0DL1
#check @RelativeFM.SpacesVerified.fpqcOfFlatSurjective
#check @RelativeFM.SpacesVerified.tag08JL
#check @RelativeFM.SpacesVerified.lemma_3_5_unconditional
#check @RelativeFM.SpacesVerified.lemma_3_5_forall_unconditional
#check @RelativeFM.SpacesVerified.lemma_3_7_unconditional
#check @RelativeFM.SpacesVerified.lemma_3_8_unconditional
#check @RelativeFM.SpacesVerified.lemma_3_7_perf_converse_unconditional
#check @RelativeFM.SpacesVerified.nonVacuity_lemma_3_5_unconditional
#check @RelativeFM.SpacesVerified.nonVacuity_lemma_3_7_unconditional
#check @RelativeFM.SpacesVerified.affinePushIsLE
#check @RelativeFM.SpacesVerified.tag08GBFour
#check @RelativeFM.SpacesVerified.affineSeparated
#check @RelativeFM.SpacesVerified.remark_4_2_1_unconditional
#check @RelativeFM.SpacesVerified.lemma_4_3_unconditional
#check @RelativeFM.SpacesVerified.lemma_4_4_unconditional
#check @RelativeFM.SpacesVerified.prop_4_5_unconditional
#check @RelativeFM.SpacesVerified.prop_4_6_unconditional
#check @RelativeFM.SpacesVerified.cor_4_7_unconditional
#check @RelativeFM.SpacesVerified.isQuasiAffineHom_of_isEtale_of_isAffine
#check @RelativeFM.SpacesVerified.thm_4_8_unconditional
#check @RelativeFM.SpacesVerified.thm_4_8_of_isAbsolutelySeparated_unconditional
#check @RelativeFM.SpacesVerified.nonVacuity_section_4_unconditional
#check @RelativeFM.SpacesVerified.Duality.tag0E55
#check @RelativeFM.SpacesVerified.Duality.chi
#check @RelativeFM.SpacesVerified.Duality.chi_naturality
#check @RelativeFM.SpacesVerified.Duality.lemma_2_24_chi
#check @RelativeFM.SpacesVerified.Duality.lemma_2_24_chi_noeth
#check @RelativeFM.SpacesVerified.Duality.sigma
#check @RelativeFM.SpacesVerified.Duality.sigma_naturality
#check @RelativeFM.SpacesVerified.Duality.lemma_2_24_sigma
#check @RelativeFM.SpacesVerified.Duality.lemma_2_24_perfect
#check @RelativeFM.SpacesVerified.Duality.upperTimesBaseChange
#check @RelativeFM.SpacesVerified.Duality.lemma_2_23_times_affine
#check @RelativeFM.SpacesVerified.Duality.lemma_2_24_nonVacuity
#check @RelativeFM.SpacesVerified.Duality.lemma_2_23_nonVacuity
#check @RelativeFM.SpacesVerified.tag08IR
#check @RelativeFM.SpacesVerified.torIndependentOfFlat
#check @RelativeFM.SpacesVerified.torIndependentSymm
#check @RelativeFM.SpacesVerified.torIndependentCompRight
#check @RelativeFM.SpacesVerified.lemma_7_20_three_imp_one_unconditional
#check @RelativeFM.SpacesVerified.lemma_7_19_unconditional
#check @RelativeFM.SpacesVerified.isIso_theta_of_isFlat_unconditional
#check @RelativeFM.SpacesVerified.lemma_7_20_one_iff_two_unconditional
#check @RelativeFM.SpacesVerified.lemma_7_20_three_imp_two_unconditional
#check @RelativeFM.SpacesVerified.lemma_7_21_one_unconditional
#check @RelativeFM.SpacesVerified.lemma_7_21_two_unconditional
#check @RelativeFM.SpacesVerified.lemma_7_21_unconditional
#check @RelativeFM.SpacesVerified.nonempty_sp_unconditional
#check @RelativeFM.SpacesVerified.lemma_7_19_id_unconditional
#check @RelativeFM.SpacesVerified.lemma_7_20_id_unconditional
#check @RelativeFM.SpacesVerified.lemma_7_21_id_unconditional
#check @RelativeFM.SpacesVerified.lemma_5_10_unconditional
#check @RelativeFM.SpacesVerified.lemma_5_11_unconditional
#check @RelativeFM.SpacesVerified.lemma_5_10_nonVacuity_unconditional
#check @RelativeFM.SpacesVerified.lemma_5_11_nonVacuity_unconditional
#check @RelativeFM.SpacesVerified.PointsSupport.mem_supportOfSheaf_iff_mem_support_sections
#check @RelativeFM.SpacesVerified.PointsSupport.sectionsHomologyIso
#check @RelativeFM.SpacesVerified.PointsSupport.isZero_pull_chartRepresentative_iff
#check @RelativeFM.SpacesVerified.PointsSupport.fgHomology_chartSections
#check @RelativeFM.SpacesVerified.PointsSupport.lemma_2_9_unconditional
#check @RelativeFM.SpacesVerified.PointsSupport.lemma_2_9_independent_unconditional
#check @RelativeFM.SpacesVerified.PointsSupport.derivedFibreSupport_eq_unconditional
#check @RelativeFM.SpacesVerified.PointsSupport.lemma_2_9_nonVacuity
#check @RelativeFM.SpacesVerified.Lemma39.isPerfect_localization_of_fibre
#check @RelativeFM.SpacesVerified.Lemma39.isBounded_fibre_of_isPerfect_localization
#check @RelativeFM.SpacesVerified.Lemma39.isZero_homology_pull_chartRepresentative_iff
#check @RelativeFM.SpacesVerified.Lemma39.exists_chart_generalization
#check @RelativeFM.SpacesVerified.Lemma39.exists_isClosedPt_mem_closure
#check @RelativeFM.SpacesVerified.Lemma39.lemma_3_9_unconditional
#check @RelativeFM.SpacesVerified.Lemma39.proposition_3_12_4someclosed_1_unconditional
#check @RelativeFM.SpacesVerified.Lemma39.proposition_3_12_4closed_1_unconditional
#check @RelativeFM.SpacesVerified.Lemma39.lemma_3_9_nonVacuity
#check @RelativeFM.SpacesVerified.pullTensorAssoc
#check @RelativeFM.SpacesVerified.pullMonoidal_unconditional
#check @RelativeFM.SpacesVerified.pullQcMonoidal_unconditional
#check @RelativeFM.SpacesVerified.pullQcMonoidal_unconditional_δ_hom
#check @RelativeFM.SpacesVerified.lemma_2_13_delta_pull_unconditional
#check @RelativeFM.SpacesVerified.lemma_2_13_delta_push_unconditional
#check @RelativeFM.SpacesVerified.lemma_2_13_delta_adj_unconditional
#check @RelativeFM.SpacesVerified.lemma_2_13_delta_pullComp_unconditional
#check @RelativeFM.SpacesVerified.lemma_2_13_delta_pullId_unconditional
#check @RelativeFM.SpacesVerified.lemma_2_13_delta_pushComp_unconditional
#check @RelativeFM.SpacesVerified.lemma_2_13_delta_pushId_unconditional
#check @RelativeFM.SpacesVerified.lemma_10_2_qc_unconditional
#check @RelativeFM.SpacesVerified.lemma_10_2_counitSquare_qc_unconditional
#check @RelativeFM.SpacesVerified.lemma_10_2_unitSquare_qc_unconditional
#check @RelativeFM.SpacesVerified.lemma_10_2_qc_of_isFlat_unconditional
#check @RelativeFM.SpacesVerified.lemma_10_2_qc_id_unconditional
#check @RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_isOpenImmersion
#check @RelativeFM.SpacesVerified.Duality.upperTimesBaseChange_open_nonVacuity
#check @RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_isPerfect_pull
#check @RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_isIso
#check @RelativeFM.SpacesVerified.Duality.upperTimesBaseChange_isIso_nonVacuity
#check @RelativeFM.SpacesVerified.Duality.upperShriekIsoOfHom
#check @RelativeFM.SpacesVerified.Duality.compactificationHom_nonVacuity
#check @RelativeFM.SpacesVerified.Duality.exists_dominating_compactification
#check @RelativeFM.SpacesVerified.Duality.nonempty_upperShriek_iso
#check @RelativeFM.SpacesVerified.Duality.upperShriek_independence_nonVacuity
#check @RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_isEtale
#check @RelativeFM.SpacesVerified.Duality.upperTimesBaseChange_etale_nonVacuity
#check @RelativeFM.SpacesVerified.Duality.rho
#check @RelativeFM.SpacesVerified.Duality.lemma_2_21_dplus
#check @RelativeFM.SpacesVerified.Duality.lemma_2_21_dplus_nonVacuity
#check @RelativeFM.SpacesVerified.Duality.shriekBaseChange
#check @RelativeFM.SpacesVerified.Duality.lemma_2_23_shriek_etale
#check @RelativeFM.SpacesVerified.Duality.lemma_2_23_shriek_open
#check @RelativeFM.SpacesVerified.Duality.lemma_2_23_shriek_nonVacuity
#check @RelativeFM.SpacesVerified.Duality.exists_kill
#check @RelativeFM.SpacesVerified.Duality.exists_kill_open
#check @RelativeFM.SpacesVerified.Duality.exists_annihilator
#check @RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_isClosed
#check @RelativeFM.SpacesVerified.Duality.lemma_2_21_proper_g
#check @RelativeFM.SpacesVerified.Duality.lemma_2_21_proper_g_nonVacuity
#check @RelativeFM.SpacesVerified.Lemma720Affine.torIndependent_of_isZero_homology
#check @RelativeFM.SpacesVerified.Lemma720Affine.pushStructureIso
#check @RelativeFM.SpacesVerified.Lemma720Affine.isZero_homology_of_iso
#check @RelativeFM.SpacesVerified.Lemma720Affine.affineLipman_unconditional
#check @RelativeFM.SpacesVerified.Lemma720Affine.affineLipman_nonVacuity
#check @RelativeFM.SpacesVerified.Lemma67.isBounded_of_perf
#check @RelativeFM.SpacesVerified.Lemma67.perf_iff_dbqc_of_representative
#check @RelativeFM.SpacesVerified.Lemma67.lemma_6_7_unconditional
#check @RelativeFM.SpacesVerified.Lemma67.perfectLocus_eq_forall
#check @RelativeFM.SpacesVerified.Lemma67.lemma_6_7_nonVacuity
#check @RelativeFM.SpacesVerified.Duality.hom_eq_zero_of_supported
#check @RelativeFM.SpacesVerified.Duality.isZero_upperTimes_of_range_subset
#check @RelativeFM.SpacesVerified.Duality.isIso_pull_upperTimesBaseChange_app_of_isZero
#check @RelativeFM.SpacesVerified.Duality.lemma_2_21_proper_comp
#check @RelativeFM.SpacesVerified.Duality.lemma_2_21_proper_comp_nonVacuity
#check @RelativeFM.SpacesVerified.Lemma720Charts.charts_unconditional
#check @RelativeFM.SpacesVerified.Lemma720Charts.essentialDensity_unconditional
#check @RelativeFM.SpacesVerified.Lemma720Charts.lemma_7_20_one_imp_three_unconditional
#check @RelativeFM.SpacesVerified.Lemma720Charts.lemma_7_20_one_imp_three_nonVacuity
#check @RelativeFM.SpacesVerified.Lemma65.isNoetherianSpace_representedSpace
#check @RelativeFM.SpacesVerified.Lemma65.isClosedImmersion_residueRep
#check @RelativeFM.SpacesVerified.Lemma65.isPseudoCoherent_push_unit
#check @RelativeFM.SpacesVerified.Lemma65.lemma_6_5_unconditional
#check @RelativeFM.SpacesVerified.Lemma65.lemma_6_5_nonVacuity
#check @RelativeFM.SpacesVerified.pullTensorBraiding
#check @RelativeFM.SpacesVerified.tensorHomDiagonalPerfect
#check @RelativeFM.SpacesVerified.exactPairingDqc_unconditional
#check @RelativeFM.SpacesVerified.pullQcBraided_unconditional
#check @RelativeFM.SpacesVerified.prop_5_12_perfect_unconditional
#check @RelativeFM.SpacesVerified.prop_5_12_perfect_nonVacuity_unconditional
#check @RelativeFM.SpacesVerified.proposition_5_12_unconditional
#check @RelativeFM.SpacesVerified.proposition_5_16_unconditional
#check @RelativeFM.SpacesVerified.proposition516Statement_holds_unconditional
#check @RelativeFM.SpacesVerified.proposition_5_16_zero_unconditional
#check @RelativeFM.SpacesVerified.Duality.pullQcIdIso
#check @RelativeFM.SpacesVerified.Duality.selfFibreFstIso
#check @RelativeFM.SpacesVerified.Duality.selfFibreSndIso
#check @RelativeFM.SpacesVerified.Duality.upperShriekIsoPullQcOfIsEtale
#check @RelativeFM.SpacesVerified.Duality.upperShriek_etale_nonVacuity
#check @RelativeFM.SpacesVerified.Duality.nonempty_compactification
#check @RelativeFM.SpacesVerified.Duality.qcqs_compactification_space
#check @RelativeFM.SpacesVerified.Duality.nonempty_rhoData
#check @RelativeFM.SpacesVerified.Duality.nagata_nonVacuity
#check @RelativeFM.SpacesVerified.coherentPullback
#check @RelativeFM.SpacesVerified.coherentEtaleChart
#check @RelativeFM.SpacesVerified.dplusCoh_pull_of_isFlat_unconditional
#check @RelativeFM.SpacesVerified.dbCohH_pull_of_isFlat_unconditional
#check @RelativeFM.SpacesVerified.dplusCoh_of_pull_chart_unconditional
#check @RelativeFM.SpacesVerified.dbCohH_of_pull_chart_unconditional
#check @RelativeFM.SpacesVerified.coherence_etaleLocal_nonVacuity
#check @RelativeFM.SpacesVerified.Section6.proposition312_3_1
#check @RelativeFM.SpacesVerified.Section6.proposition312SomeClosed
#check @RelativeFM.SpacesVerified.Section6.prop_6_15_1_unconditional
#check @RelativeFM.SpacesVerified.Section6.lemma_6_14_unconditional
#check @RelativeFM.SpacesVerified.Section6.thm_6_16_fst_of_one_unconditional
#check @RelativeFM.SpacesVerified.Section6.thm_6_16_snd_of_one_unconditional
#check @RelativeFM.SpacesVerified.Section6.thm_6_16_fst_one_iff_six_unconditional
#check @RelativeFM.SpacesVerified.Section6.thm_6_16_snd_one_iff_six_unconditional
#check @RelativeFM.SpacesVerified.Section6.corollary_1_4_mp_unconditional
#check @RelativeFM.SpacesVerified.closedPointResidue
#check @RelativeFM.SpacesVerified.proposition_6_2_unconditional
#check @RelativeFM.SpacesVerified.theorem_1_3_unconditional
#check @RelativeFM.SpacesVerified.Section6.prop_6_15_2_unconditional
#check @RelativeFM.SpacesVerified.Section6.prop_6_15_3_unconditional
#check @RelativeFM.SpacesVerified.Section6.thm_6_16_unconditional
#check @RelativeFM.SpacesVerified.Section6.theorem_1_5_unconditional
#check @RelativeFM.SpacesVerified.Section6.corollary_6_18_unconditional
#check @RelativeFM.SpacesVerified.Section6.corollary_1_4_unconditional
#check @RelativeFM.SpacesVerified.Section6.proposition_6_8_mpr_unconditional
#check @RelativeFM.SpacesVerified.Section6.etalePullbackSheafHom
#check @RelativeFM.SpacesVerified.Section6.lemma67Statement
#check @RelativeFM.SpacesVerified.Section6.lemma32Statement
#check @RelativeFM.SpacesVerified.Section6.lemma_8_3_unconditional
#check @RelativeFM.SpacesVerified.Section6.proposition_12_8_unconditional
#check @RelativeFM.SpacesVerified.theorem_5_18_unconditional
#check @RelativeFM.SpacesVerified.theorem_5_18_nonVacuity
#check @RelativeFM.SpacesVerified.lemma_9_5_unconditional
#check @RelativeFM.SpacesVerified.proposition_10_5_unconditional
#check @RelativeFM.SpacesVerified.Duality.derivedCategoryBPlus_twistedInverseImage_of_isProper
#check @RelativeFM.SpacesVerified.Duality.isZero_representedZariskiPullback_iff
#check @RelativeFM.SpacesVerified.Duality.coh_iff_isCoherent
#check @RelativeFM.SpacesVerified.Duality.coh_representedZariskiPullback_iff
#check @RelativeFM.SpacesVerified.Duality.coh_of_iso
#check @RelativeFM.SpacesVerified.Duality.dplusCoh_of_iso
#check @RelativeFM.SpacesVerified.Duality.dplusCoh_representedDuality_iff
#check @RelativeFM.SpacesVerified.Duality.dplusCoh_representedRightAdjoint
#check @RelativeFM.SpacesVerified.Duality.dplusCoh_representedRightAdjoint_nonVacuity
#check @RelativeFM.SpacesVerified.Duality.exists_isOpenImmersion_isProper_of_isAffine
#check @RelativeFM.SpacesVerified.Duality.coherentPullback
#check @RelativeFM.SpacesVerified.Duality.exists_siteCompactification_of_isAffine
#check @RelativeFM.SpacesVerified.Duality.exists_compactification_dplusCoh_upperShriek
#check @RelativeFM.SpacesVerified.Duality.exists_compactification_dplusCoh_upperShriek_nonVacuity
#check @RelativeFM.SpacesVerified.Duality.dplusQc_upperShriek
#check @RelativeFM.SpacesVerified.Duality.coherentEtaleChart
#check @RelativeFM.SpacesVerified.Duality.exists_affine_surjective_chart
#check @RelativeFM.SpacesVerified.Duality.exists_noetherian_chart
#check @RelativeFM.SpacesVerified.Duality.nonempty_compactification_p_comp_j
#check @RelativeFM.SpacesVerified.Duality.dplusCoh_pull_chart_upperShriek
#check @RelativeFM.SpacesVerified.Duality.lemma_5_15
#check @RelativeFM.SpacesVerified.Duality.lemma_5_15_nonVacuity
#check @RelativeFM.SpacesVerified.Reflexive.lemma_8_5_unconditional
#check @RelativeFM.SpacesVerified.Reflexive.lemma_8_5_nonVacuity
#check @RelativeFM.SpacesVerified.Reflexive.lemma_5_3_pseudoCoherentStatement_unconditional
#check @RelativeFM.SpacesVerified.BaseChangeAdjoints.proposition93KernelStatement_unconditional
#check @RelativeFM.SpacesVerified.BaseChangeAdjoints.corollary_9_4_unconditional
#check @RelativeFM.SpacesVerified.DescentAscent.lemma_10_9_unconditional
#check @RelativeFM.SpacesVerified.DescentAscent.proposition_10_12_unconditional
#check @RelativeFM.SpacesVerified.DescentAscent.proposition_10_11_one_unconditional
#check @RelativeFM.SpacesVerified.DescentAscent.theorem_10_13_one_iff_two_unconditional
#check @RelativeFM.SpacesVerified.Duality.isPerfect_of_isFlat_of_isLocallyOfFinitePresentation
#check @RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_isEtale_of_isPerfect
#check @RelativeFM.SpacesVerified.Duality.upperTimesBaseChange_etale_perfect_nonVacuity
#check @RelativeFM.SpacesVerified.Duality.isFiniteType_of_isNoethSepFpHom
#check @RelativeFM.SpacesVerified.Duality.lemma_2_21_exists
#check @RelativeFM.SpacesVerified.braid_hom_braid_hom
#check @RelativeFM.SpacesVerified.reflexMap_comp_map_reflexMap
#check @RelativeFM.SpacesVerified.comp_reflexMap
#check @RelativeFM.SpacesVerified.isZero_of_iso_biprod
#check @RelativeFM.SpacesVerified.isIso_of_isSplitMono_of_iso
#check @RelativeFM.SpacesVerified.lemma_8_3_twoImpOne
#check @RelativeFM.SpacesVerified.lemma_8_3_full_unconditional
#check @RelativeFM.SpacesVerified.lemma_8_3_hypotheses_satisfiable_unconditional
#check @RelativeFM.SpacesVerified.exists_representative_isClosedImmersion
#check @RelativeFM.SpacesVerified.closedPointFiniteType
#check @RelativeFM.SpacesVerified.properPushforwardMinusCoh
#check @RelativeFM.SpacesVerified.isPseudoCoherent_push_of_isProper_unconditional
#check @RelativeFM.SpacesVerified.remark_2_7_dqc_unconditional
#check @RelativeFM.SpacesVerified.Duality.isPerfect_pull_push_of_isPerfect
#check @RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_isOpenImmersion_of_isPerfect
#check @RelativeFM.SpacesVerified.Duality.upperTimesBaseChange_open_perfect_nonVacuity
#check @RelativeFM.SpacesVerified.Duality.nonempty_rhoData_of_isNoethSepFpHom
#check @RelativeFM.SpacesVerified.Duality.lemma_2_21_proper_g_exists
#check @RelativeFM.SpacesVerified.Duality.lemma_2_21_proper_comp_exists
#check @RelativeFM.SpacesVerified.PerfectLocus.fibreCohomologyVanishes_of_isPerfect_baseChange
#check @RelativeFM.SpacesVerified.PerfectLocus.exists_away_isPerfect_of_isPerfect_baseChange
#check @RelativeFM.SpacesVerified.PerfectLocus.exists_away_isPerfect_nonVacuity
#check @RelativeFM.SpacesVerified.PerfectLocus.isPerfect_sections_extension_of_isPerfect_pull
#check @RelativeFM.SpacesVerified.PerfectLocus.isPerfect_pull_of_isPerfect_sections_extension
#check @RelativeFM.SpacesVerified.PerfectLocus.exists_basicOpen_isPerfect
#check @RelativeFM.SpacesVerified.PerfectLocus.isPseudoCoherent_sections_and_isGE
#check @RelativeFM.SpacesVerified.PerfectLocus.mem_basicOpen_of_notMem_comap_primeIdealOf
#check @RelativeFM.SpacesVerified.PerfectLocus.isOpen_perfectLocus
#check @RelativeFM.SpacesVerified.PerfectLocus.isPerfect_pull_perfectLocusι
#check @RelativeFM.SpacesVerified.PerfectLocus.range_pointsMap_subset_perfectLocus
#check @RelativeFM.SpacesVerified.PerfectLocus.exists_lift_perfectLocusι
#check @RelativeFM.SpacesVerified.PerfectLocus.range_pointsMap_subset_perfectLocus_nonVacuity
#check @RelativeFM.SpacesVerified.PerfectLocus.exists_isCompact_isOpen_subset_perfectLocus
#check @RelativeFM.SpacesVerified.PerfectLocus.exists_isQuasiCompactSpace_lift_isPerfect
#check @RelativeFM.SpacesVerified.Duality.isPerfect_pull_push_of_isCompactObject
#check @RelativeFM.SpacesVerified.Duality.isCompactObject_and_isWeakTriangulatedGenerator_pull_of_isOpenImmersion
#check @RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect_of_isQuasiAffine
#check @RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect
#check @RelativeFM.SpacesVerified.Duality.upperTimesBaseChange_flat_perfect_nonVacuity
#check @RelativeFM.SpacesVerified.fieldDual
#check @RelativeFM.SpacesVerified.lemma61Statement
#check @RelativeFM.SpacesVerified.remark_2_6_unconditional
#check @RelativeFM.SpacesVerified.remark_2_7_unconditional
#check @RelativeFM.SpacesVerified.lemma_12_2_unconditional
#check @RelativeFM.SpacesVerified.theorem_12_9_unconditional
#check @RelativeFM.SpacesVerified.theorem_1_2_unconditional
#check @RelativeFM.SpacesVerified.theorem_12_3_unconditional
#check @RelativeFM.SpacesVerified.proposition_10_11_two_unconditional
#check @RelativeFM.SpacesVerified.theorem_10_13_unconditional
#check @RelativeFM.SpacesVerified.theorem_1_6_unconditional
#check @RelativeFM.SpacesVerified.lemma_9_2_unconditional
#check @RelativeFM.SpacesVerified.pullTensorComp
#check @RelativeFM.SpacesVerified.lemmaA7Statement
#check @RelativeFM.SpacesVerified.proposition_9_3_unconditional
#check @RelativeFM.SpacesVerified.proposition_9_6_unconditional
#check @RelativeFM.SpacesVerified.corollary_12_4_unconditional
#check @RelativeFM.SpacesVerified.corollary_12_5_unconditional
#check @RelativeFM.SpacesVerified.areFourierMukaiPartners_baseChange_unconditional
#check @RelativeFM.SpacesVerified.isUnit_Δ_curveXCubedMinusX
#check @RelativeFM.SpacesVerified.isGenusOneCurve_nonVacuity
#check @RelativeFM.SpacesVerified.pullUnitComp
#check @RelativeFM.SpacesVerified.proposition_11_4_cone_unconditional
#check @RelativeFM.SpacesVerified.proposition_11_4_unconditional
#print axioms RelativeFM.SpacesVerified.tag06UQ
#print axioms RelativeFM.SpacesVerified.tag08F4
#print axioms RelativeFM.SpacesVerified.tag08F5
#print axioms RelativeFM.SpacesVerified.tag08FA
#print axioms RelativeFM.SpacesVerified.Dqc_isTriangulated
#print axioms RelativeFM.SpacesVerified.tag06LT
#print axioms RelativeFM.SpacesVerified.isQuasiCompactOfIsIso
#print axioms RelativeFM.SpacesVerified.universallyClosedOfIsIso
#print axioms RelativeFM.SpacesVerified.isFlatId
#print axioms RelativeFM.SpacesVerified.affineQuasiSeparated
#print axioms RelativeFM.SpacesVerified.setup_hypotheses_satisfiable_unconditional
#print axioms RelativeFM.SpacesVerified.tag06Z0Exact
#print axioms RelativeFM.SpacesVerified.tag06Z0Qcoh
#print axioms RelativeFM.SpacesVerified.tag06Z0
#print axioms RelativeFM.SpacesVerified.tag07TY
#print axioms RelativeFM.SpacesVerified.tag021R
#print axioms RelativeFM.SpacesVerified.lp26_cor_1_2_affine_unconditional
#print axioms RelativeFM.SpacesVerified.lp26_cor_1_2_affine_int_unconditional
#print axioms RelativeFM.SpacesVerified.tag08F3
#print axioms RelativeFM.SpacesVerified.supportTriangulated
#print axioms RelativeFM.SpacesVerified.supportedDirectSums
#print axioms RelativeFM.SpacesVerified.tag0AEC
#print axioms RelativeFM.SpacesVerified.tag0AED
#print axioms RelativeFM.SpacesVerified.tag0GFD
#print axioms RelativeFM.SpacesVerified.affineQuasiSeparatedYoneda
#print axioms RelativeFM.SpacesVerified.containsTerminal
#print axioms RelativeFM.SpacesVerified.lemma_A_9_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_A_9_affine_univ_unconditional
#print axioms RelativeFM.SpacesVerified.compIsoAgree
#print axioms RelativeFM.SpacesVerified.flatBaseChange
#print axioms RelativeFM.SpacesVerified.tag08IN
#print axioms RelativeFM.SpacesVerified.lemma_6_11_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_10_1_of_flatBaseChange
#print axioms RelativeFM.SpacesVerified.flatBaseChangePulled
#print axioms RelativeFM.SpacesVerified.flatBaseChangeLeftQc_of_isFlat
#print axioms RelativeFM.SpacesVerified.lemma_10_1_unconditional
#print axioms RelativeFM.SpacesVerified.nonVacuity_lemma_10_1_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_6_11_id_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_10_1_id_unconditional
#print axioms RelativeFM.SpacesVerified.tag0GFI
#print axioms RelativeFM.SpacesVerified.perfectBoundedAboveSupported
#print axioms RelativeFM.SpacesVerified.tag09M8
#print axioms RelativeFM.SpacesVerified.perfectBoundedAbove
#print axioms RelativeFM.SpacesVerified.tag09MB
#print axioms RelativeFM.SpacesVerified.tag08FB
#print axioms RelativeFM.SpacesVerified.tag08FABound
#print axioms RelativeFM.SpacesVerified.tag0AFJ
#print axioms RelativeFM.SpacesVerified.perfectPseudoCoherent
#print axioms RelativeFM.SpacesVerified.tag08FVTwo
#print axioms RelativeFM.SpacesVerified.pseudoCoherentFromOfIsLE
#print axioms RelativeFM.SpacesVerified.tag08FU2
#print axioms RelativeFM.SpacesVerified.perfectQcoh
#print axioms RelativeFM.SpacesVerified.tag08HP
#print axioms RelativeFM.SpacesVerified.tag073B
#print axioms RelativeFM.SpacesVerified.openSubspaceQuasiCompact
#print axioms RelativeFM.SpacesVerified.tag08IK
#print axioms RelativeFM.SpacesVerified.tag079Q
#print axioms RelativeFM.SpacesVerified.tag0A8G
#print axioms RelativeFM.SpacesVerified.rightAdjointCoproducts
#print axioms RelativeFM.SpacesVerified.pullbackSupport
#print axioms RelativeFM.SpacesVerified.pullbackDisjoint
#print axioms RelativeFM.SpacesVerified.etaleRestrictionSupport
#print axioms RelativeFM.SpacesVerified.openImmersionCounit
#print axioms RelativeFM.SpacesVerified.quasiCompactSource
#print axioms RelativeFM.SpacesVerified.tag073BTwo
#print axioms RelativeFM.SpacesVerified.compactComplPreimage
#print axioms RelativeFM.SpacesVerified.perfectPullback
#print axioms RelativeFM.SpacesVerified.tag08GGUnit
#print axioms RelativeFM.SpacesVerified.tag08GGCounit
#print axioms RelativeFM.SpacesVerified.edsTop
#print axioms RelativeFM.SpacesVerified.supportEmpty
#print axioms RelativeFM.SpacesVerified.tag09IT
#print axioms RelativeFM.SpacesVerified.edsOfComplSubset
#print axioms RelativeFM.SpacesVerified.lemma_5_5_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_5_5_dqc_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_5_6_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_5_6_dqcZ_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_5_7_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_5_7_supported_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_5_9_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_5_9_minus_noetherian_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_5_9_bounded_noetherian_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_5_9_minus_eq_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_5_9_bounded_eq_unconditional
#print axioms RelativeFM.SpacesVerified.proposition_5_8_unconditional
#print axioms RelativeFM.SpacesVerified.corollary_1_2_unconditional
#print axioms RelativeFM.SpacesVerified.corollary_1_2_dqc_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_A_4_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_A_6_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_A_6_bounded_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_A_9_preferred_univ_unconditional
#print axioms RelativeFM.SpacesVerified.nonVacuity_lemma_5_5_unconditional
#print axioms RelativeFM.SpacesVerified.nonVacuity_lemma_5_6_unconditional
#print axioms RelativeFM.SpacesVerified.nonVacuity_lemma_5_7_unconditional
#print axioms RelativeFM.SpacesVerified.nonVacuity_lemma_5_9_unconditional
#print axioms RelativeFM.SpacesVerified.nonVacuity_lemma_5_9_noetherian_unconditional
#print axioms RelativeFM.SpacesVerified.proposition_5_8_nonVacuity_unconditional
#print axioms RelativeFM.SpacesVerified.corollary_1_2_nonVacuity_unconditional
#print axioms RelativeFM.SpacesVerified.corollary_1_2_int_witness_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_A_4_nonVacuity_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_A_6_nonVacuity_unconditional
#print axioms RelativeFM.SpacesVerified.nonVacuity_detectsBelowUniformly_affine_unconditional
#print axioms RelativeFM.SpacesVerified.koszulSp_eq_koszul
#print axioms RelativeFM.SpacesVerified.vanishesWhereUnitSp_eq
#print axioms RelativeFM.SpacesVerified.unitLocusSieveSp_eq
#print axioms RelativeFM.SpacesVerified.koszulTorsion
#print axioms RelativeFM.SpacesVerified.koszulDetection
#print axioms RelativeFM.SpacesVerified.koszulQcoh
#print axioms RelativeFM.SpacesVerified.koszulCompact
#print axioms RelativeFM.SpacesVerified.unitLocusList
#print axioms RelativeFM.SpacesVerified.koszulRestrict
#print axioms RelativeFM.SpacesVerified.vanishesWhereUnit
#print axioms RelativeFM.SpacesVerified.edsOpenQc
#print axioms RelativeFM.SpacesVerified.edsOpenQs
#print axioms RelativeFM.SpacesVerified.openCounit
#print axioms RelativeFM.SpacesVerified.pushforwardQcohDerived
#print axioms RelativeFM.SpacesVerified.perfectQcohSupported
#print axioms RelativeFM.SpacesVerified.rangeOpenSubspace
#print axioms RelativeFM.SpacesVerified.preimageQc
#print axioms RelativeFM.SpacesVerified.shriekSupport
#print axioms RelativeFM.SpacesVerified.shriekPerfect
#print axioms RelativeFM.SpacesVerified.shriekRestrictOpen
#print axioms RelativeFM.SpacesVerified.tag09IV
#print axioms RelativeFM.SpacesVerified.supportPullbackEtale
#print axioms RelativeFM.SpacesVerified.stepInputs
#print axioms RelativeFM.SpacesVerified.supportedDetectsBelowStatement_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_A_9_preferred_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_A_9_detectsBelowUniformly_unconditional
#print axioms RelativeFM.SpacesVerified.nonVacuity_detectsBelowUniformly_unconditional
#print axioms RelativeFM.SpacesVerified.nonVacuity_detectsBelowUniformly_affine_general_unconditional
#print axioms RelativeFM.SpacesVerified.proposition_5_8_standard_unconditional
#print axioms RelativeFM.SpacesVerified.corollary_1_2_standard_unconditional
#print axioms RelativeFM.SpacesVerified.proposition_5_8_standard_nonVacuity_unconditional
#print axioms RelativeFM.SpacesVerified.corollary_1_2_standard_nonVacuity_unconditional
#print axioms RelativeFM.SpacesVerified.locallySmall_D
#print axioms RelativeFM.SpacesVerified.locallySmall_dqcZ_unconditional
#print axioms RelativeFM.SpacesVerified.locallySmall_qcohDerived
#print axioms RelativeFM.SpacesVerified.theorem_1_1_dqcZ_unconditional
#print axioms RelativeFM.SpacesVerified.theorem_1_1_dqcZ_nonVacuity_unconditional
#print axioms RelativeFM.SpacesVerified.theorem_1_1_dqcZ_nonVacuity_affine_unconditional
#print axioms RelativeFM.SpacesVerified.coherentOfIso
#print axioms RelativeFM.SpacesVerified.coherentOfIsZero
#print axioms RelativeFM.SpacesVerified.corollary_1_2_coherent_unconditional
#print axioms RelativeFM.SpacesVerified.corollary_1_2_coherent_nonVacuity_unconditional
#print axioms RelativeFM.SpacesVerified.corollary_1_2_coherent_int_unconditional
#print axioms RelativeFM.SpacesVerified.inPreferredClass_standardTStructure_of_standardWA_unconditional
#print axioms RelativeFM.SpacesVerified.inPreferredClass_standardTStructure_unconditional
#print axioms RelativeFM.SpacesVerified.minusC_boundedC_eq_standard_of_standardWA_unconditional
#print axioms RelativeFM.SpacesVerified.minusC_boundedC_eq_standard_unconditional
#print axioms RelativeFM.SpacesVerified.flatPullbackExact
#print axioms RelativeFM.SpacesVerified.flatPullbackSupport
#print axioms RelativeFM.SpacesVerified.flatOfSmooth
#print axioms RelativeFM.SpacesVerified.affinePushforwardConservative
#print axioms RelativeFM.SpacesVerified.lemma_2_14_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_2_14_isIso_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_2_15_homology_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_2_15_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_2_18_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_3_2_of_factorization_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_3_2_unconditional
#print axioms RelativeFM.SpacesVerified.nonVacuity_faithfullyFlat_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_3_2_nonVacuity_unconditional
#print axioms RelativeFM.SpacesVerified.tag0E55
#print axioms RelativeFM.SpacesVerified.tag04NX
#print axioms RelativeFM.SpacesVerified.lemma_2_22_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_2_22_hypotheses_satisfiable_unconditional
#print axioms RelativeFM.SpacesVerified.tag0CR4
#print axioms RelativeFM.SpacesVerified.tag0A8A
#print axioms RelativeFM.SpacesVerified.tag08I3Perfect
#print axioms RelativeFM.SpacesVerified.internalHomAdj_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_2_11_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_2_11_of_isPseudoCoherent_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_2_16_perfect_qcqs_unconditional
#print axioms RelativeFM.SpacesVerified.exists_coherator_affine_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_2_11_nonVacuity_unconditional
#print axioms RelativeFM.SpacesVerified.tag09JB
#print axioms RelativeFM.SpacesVerified.tag0GFH
#print axioms RelativeFM.SpacesVerified.tag0GFIQuasiPerfect
#print axioms RelativeFM.SpacesVerified.qcohTruncLE
#print axioms RelativeFM.SpacesVerified.structureSheafQcoh
#print axioms RelativeFM.SpacesVerified.gl26_lemma_5_9_unconditional
#print axioms RelativeFM.SpacesVerified.gl26_lemma_5_9_app_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_5_3_tensor_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_5_3_bounded_of_bounded_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_5_3_bounded_unconditional
#print axioms RelativeFM.SpacesVerified.isCoherentOnSite_homology_smallEtaleDerivedSheafHom
#print axioms RelativeFM.SpacesVerified.isPseudoCoherent_smallEtaleDerivedSheafHom
#print axioms RelativeFM.SpacesVerified.lemma_5_3_pseudoCoherent_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_5_3_dbCoh_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_5_13_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_5_14_unconditional
#print axioms RelativeFM.SpacesVerified.proposition_5_6_unconditional
#print axioms RelativeFM.SpacesVerified.proposition_6_8_mpr_of_theorem_1_3
#print axioms RelativeFM.SpacesVerified.upperTimes_id_structureSheaf_coh
#print axioms RelativeFM.SpacesVerified.lemma_5_3_pseudoCoherent_nonVacuity
#print axioms RelativeFM.SpacesVerified.properness08IK
#print axioms RelativeFM.SpacesVerified.properness08GK
#print axioms RelativeFM.SpacesVerified.properFiniteTypeSupport
#print axioms RelativeFM.SpacesVerified.coherentFiniteType
#print axioms RelativeFM.SpacesVerified.perfectTensorPseudoCoherent
#print axioms RelativeFM.SpacesVerified.gl26_lemma_5_7_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_6_1_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_6_1_minus_unconditional
#print axioms RelativeFM.SpacesVerified.proposition_6_2_mp_unconditional
#print axioms RelativeFM.SpacesVerified.properNoetherian
#print axioms RelativeFM.SpacesVerified.tensorIsLE
#print axioms RelativeFM.SpacesVerified.lemma_6_10_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_6_12_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_6_13_unconditional
#print axioms RelativeFM.SpacesVerified.proposition_6_8_mp_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_A_2_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_A_3_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_A_7_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_A_8_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_2_25_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_2_26_unconditional
#print axioms RelativeFM.SpacesVerified.etaleBaseChange
#print axioms RelativeFM.SpacesVerified.lemma_5_4_of_isAffineHom_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_5_4_of_factorization_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_5_4_unconditional
#print axioms RelativeFM.SpacesVerified.exists_isCompactGeneratorQc_unconditional
#print axioms RelativeFM.SpacesVerified.isIso_sheafHomPullbackMap_of_hasFiniteTorDimension
#print axioms RelativeFM.SpacesVerified.lemma_2_16_pseudoCoherent_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_2_16_pseudoCoherent_qcqs_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_2_16_pseudoCoherent_nonVacuity_unconditional
#print axioms RelativeFM.SpacesVerified.affinePushforwardLE
#print axioms RelativeFM.SpacesVerified.pushforwardGE
#print axioms RelativeFM.SpacesVerified.tag068V
#print axioms RelativeFM.SpacesVerified.perfectTensorGE
#print axioms RelativeFM.SpacesVerified.perfectTensorLE
#print axioms RelativeFM.SpacesVerified.lemma_3_1_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_3_1_structureSheaf_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_3_3_unconditional
#print axioms RelativeFM.SpacesVerified.proposition_3_12_1_2_unconditional
#print axioms RelativeFM.SpacesVerified.proposition_3_12_2_3_unconditional
#print axioms RelativeFM.SpacesVerified.proposition_3_12_3_4_unconditional
#print axioms RelativeFM.SpacesVerified.proposition_3_12_1_5_unconditional
#print axioms RelativeFM.SpacesVerified.proposition_3_12_5_6_unconditional
#print axioms RelativeFM.SpacesVerified.isPerfect_iff_fibreUniformlyBoundedBelow_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_3_4_of_fibreUniformlyBoundedBelow_unconditional
#print axioms RelativeFM.SpacesVerified.isPerfect_of_isPseudoCoherent_of_isGE_of_forall_fieldValuedPoint
#print axioms RelativeFM.SpacesVerified.proposition_3_12_4_1_unconditional
#print axioms RelativeFM.SpacesVerified.proposition_3_12_1_iff_4_unconditional
#print axioms RelativeFM.SpacesVerified.proposition_3_12_3_1_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_3_4_unconditional
#print axioms RelativeFM.SpacesVerified.exists_single_retract_of_not_isZero_homology_of_field
#print axioms RelativeFM.SpacesVerified.isPerfect_of_isPseudoCoherent_of_isGE_of_forall_fieldValuedPoint_hom
#print axioms RelativeFM.SpacesVerified.exists_subsingleton_hom_pull_shift_unitD
#print axioms RelativeFM.SpacesVerified.lemma_3_6_unconditional
#print axioms RelativeFM.SpacesVerified.proposition_3_12_6_1_unconditional
#print axioms RelativeFM.SpacesVerified.proposition_3_12_5_1_unconditional
#print axioms RelativeFM.SpacesVerified.perfectEtaleCovering
#print axioms RelativeFM.SpacesVerified.pseudoCoherentPullback
#print axioms RelativeFM.SpacesVerified.tag0DL1
#print axioms RelativeFM.SpacesVerified.fpqcOfFlatSurjective
#print axioms RelativeFM.SpacesVerified.tag08JL
#print axioms RelativeFM.SpacesVerified.lemma_3_5_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_3_5_forall_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_3_7_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_3_8_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_3_7_perf_converse_unconditional
#print axioms RelativeFM.SpacesVerified.nonVacuity_lemma_3_5_unconditional
#print axioms RelativeFM.SpacesVerified.nonVacuity_lemma_3_7_unconditional
#print axioms RelativeFM.SpacesVerified.affinePushIsLE
#print axioms RelativeFM.SpacesVerified.tag08GBFour
#print axioms RelativeFM.SpacesVerified.affineSeparated
#print axioms RelativeFM.SpacesVerified.remark_4_2_1_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_4_3_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_4_4_unconditional
#print axioms RelativeFM.SpacesVerified.prop_4_5_unconditional
#print axioms RelativeFM.SpacesVerified.prop_4_6_unconditional
#print axioms RelativeFM.SpacesVerified.cor_4_7_unconditional
#print axioms RelativeFM.SpacesVerified.isQuasiAffineHom_of_isEtale_of_isAffine
#print axioms RelativeFM.SpacesVerified.thm_4_8_unconditional
#print axioms RelativeFM.SpacesVerified.thm_4_8_of_isAbsolutelySeparated_unconditional
#print axioms RelativeFM.SpacesVerified.nonVacuity_section_4_unconditional
#print axioms RelativeFM.SpacesVerified.Duality.tag0E55
#print axioms RelativeFM.SpacesVerified.Duality.chi
#print axioms RelativeFM.SpacesVerified.Duality.chi_naturality
#print axioms RelativeFM.SpacesVerified.Duality.lemma_2_24_chi
#print axioms RelativeFM.SpacesVerified.Duality.lemma_2_24_chi_noeth
#print axioms RelativeFM.SpacesVerified.Duality.sigma
#print axioms RelativeFM.SpacesVerified.Duality.sigma_naturality
#print axioms RelativeFM.SpacesVerified.Duality.lemma_2_24_sigma
#print axioms RelativeFM.SpacesVerified.Duality.lemma_2_24_perfect
#print axioms RelativeFM.SpacesVerified.Duality.upperTimesBaseChange
#print axioms RelativeFM.SpacesVerified.Duality.lemma_2_23_times_affine
#print axioms RelativeFM.SpacesVerified.Duality.lemma_2_24_nonVacuity
#print axioms RelativeFM.SpacesVerified.Duality.lemma_2_23_nonVacuity
#print axioms RelativeFM.SpacesVerified.tag08IR
#print axioms RelativeFM.SpacesVerified.torIndependentOfFlat
#print axioms RelativeFM.SpacesVerified.torIndependentSymm
#print axioms RelativeFM.SpacesVerified.torIndependentCompRight
#print axioms RelativeFM.SpacesVerified.lemma_7_20_three_imp_one_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_7_19_unconditional
#print axioms RelativeFM.SpacesVerified.isIso_theta_of_isFlat_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_7_20_one_iff_two_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_7_20_three_imp_two_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_7_21_one_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_7_21_two_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_7_21_unconditional
#print axioms RelativeFM.SpacesVerified.nonempty_sp_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_7_19_id_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_7_20_id_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_7_21_id_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_5_10_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_5_11_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_5_10_nonVacuity_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_5_11_nonVacuity_unconditional
#print axioms RelativeFM.SpacesVerified.PointsSupport.mem_supportOfSheaf_iff_mem_support_sections
#print axioms RelativeFM.SpacesVerified.PointsSupport.sectionsHomologyIso
#print axioms RelativeFM.SpacesVerified.PointsSupport.isZero_pull_chartRepresentative_iff
#print axioms RelativeFM.SpacesVerified.PointsSupport.fgHomology_chartSections
#print axioms RelativeFM.SpacesVerified.PointsSupport.lemma_2_9_unconditional
#print axioms RelativeFM.SpacesVerified.PointsSupport.lemma_2_9_independent_unconditional
#print axioms RelativeFM.SpacesVerified.PointsSupport.derivedFibreSupport_eq_unconditional
#print axioms RelativeFM.SpacesVerified.PointsSupport.lemma_2_9_nonVacuity
#print axioms RelativeFM.SpacesVerified.Lemma39.isPerfect_localization_of_fibre
#print axioms RelativeFM.SpacesVerified.Lemma39.isBounded_fibre_of_isPerfect_localization
#print axioms RelativeFM.SpacesVerified.Lemma39.isZero_homology_pull_chartRepresentative_iff
#print axioms RelativeFM.SpacesVerified.Lemma39.exists_chart_generalization
#print axioms RelativeFM.SpacesVerified.Lemma39.exists_isClosedPt_mem_closure
#print axioms RelativeFM.SpacesVerified.Lemma39.lemma_3_9_unconditional
#print axioms RelativeFM.SpacesVerified.Lemma39.proposition_3_12_4someclosed_1_unconditional
#print axioms RelativeFM.SpacesVerified.Lemma39.proposition_3_12_4closed_1_unconditional
#print axioms RelativeFM.SpacesVerified.Lemma39.lemma_3_9_nonVacuity
#print axioms RelativeFM.SpacesVerified.pullTensorAssoc
#print axioms RelativeFM.SpacesVerified.pullMonoidal_unconditional
#print axioms RelativeFM.SpacesVerified.pullQcMonoidal_unconditional
#print axioms RelativeFM.SpacesVerified.pullQcMonoidal_unconditional_δ_hom
#print axioms RelativeFM.SpacesVerified.lemma_2_13_delta_pull_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_2_13_delta_push_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_2_13_delta_adj_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_2_13_delta_pullComp_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_2_13_delta_pullId_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_2_13_delta_pushComp_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_2_13_delta_pushId_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_10_2_qc_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_10_2_counitSquare_qc_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_10_2_unitSquare_qc_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_10_2_qc_of_isFlat_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_10_2_qc_id_unconditional
#print axioms RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_isOpenImmersion
#print axioms RelativeFM.SpacesVerified.Duality.upperTimesBaseChange_open_nonVacuity
#print axioms RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_isPerfect_pull
#print axioms RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_isIso
#print axioms RelativeFM.SpacesVerified.Duality.upperTimesBaseChange_isIso_nonVacuity
#print axioms RelativeFM.SpacesVerified.Duality.upperShriekIsoOfHom
#print axioms RelativeFM.SpacesVerified.Duality.compactificationHom_nonVacuity
#print axioms RelativeFM.SpacesVerified.Duality.exists_dominating_compactification
#print axioms RelativeFM.SpacesVerified.Duality.nonempty_upperShriek_iso
#print axioms RelativeFM.SpacesVerified.Duality.upperShriek_independence_nonVacuity
#print axioms RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_isEtale
#print axioms RelativeFM.SpacesVerified.Duality.upperTimesBaseChange_etale_nonVacuity
#print axioms RelativeFM.SpacesVerified.Duality.rho
#print axioms RelativeFM.SpacesVerified.Duality.lemma_2_21_dplus
#print axioms RelativeFM.SpacesVerified.Duality.lemma_2_21_dplus_nonVacuity
#print axioms RelativeFM.SpacesVerified.Duality.shriekBaseChange
#print axioms RelativeFM.SpacesVerified.Duality.lemma_2_23_shriek_etale
#print axioms RelativeFM.SpacesVerified.Duality.lemma_2_23_shriek_open
#print axioms RelativeFM.SpacesVerified.Duality.lemma_2_23_shriek_nonVacuity
#print axioms RelativeFM.SpacesVerified.Duality.exists_kill
#print axioms RelativeFM.SpacesVerified.Duality.exists_kill_open
#print axioms RelativeFM.SpacesVerified.Duality.exists_annihilator
#print axioms RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_isClosed
#print axioms RelativeFM.SpacesVerified.Duality.lemma_2_21_proper_g
#print axioms RelativeFM.SpacesVerified.Duality.lemma_2_21_proper_g_nonVacuity
#print axioms RelativeFM.SpacesVerified.Lemma720Affine.torIndependent_of_isZero_homology
#print axioms RelativeFM.SpacesVerified.Lemma720Affine.pushStructureIso
#print axioms RelativeFM.SpacesVerified.Lemma720Affine.isZero_homology_of_iso
#print axioms RelativeFM.SpacesVerified.Lemma720Affine.affineLipman_unconditional
#print axioms RelativeFM.SpacesVerified.Lemma720Affine.affineLipman_nonVacuity
#print axioms RelativeFM.SpacesVerified.Lemma67.isBounded_of_perf
#print axioms RelativeFM.SpacesVerified.Lemma67.perf_iff_dbqc_of_representative
#print axioms RelativeFM.SpacesVerified.Lemma67.lemma_6_7_unconditional
#print axioms RelativeFM.SpacesVerified.Lemma67.perfectLocus_eq_forall
#print axioms RelativeFM.SpacesVerified.Lemma67.lemma_6_7_nonVacuity
#print axioms RelativeFM.SpacesVerified.Duality.hom_eq_zero_of_supported
#print axioms RelativeFM.SpacesVerified.Duality.isZero_upperTimes_of_range_subset
#print axioms RelativeFM.SpacesVerified.Duality.isIso_pull_upperTimesBaseChange_app_of_isZero
#print axioms RelativeFM.SpacesVerified.Duality.lemma_2_21_proper_comp
#print axioms RelativeFM.SpacesVerified.Duality.lemma_2_21_proper_comp_nonVacuity
#print axioms RelativeFM.SpacesVerified.Lemma720Charts.charts_unconditional
#print axioms RelativeFM.SpacesVerified.Lemma720Charts.essentialDensity_unconditional
#print axioms RelativeFM.SpacesVerified.Lemma720Charts.lemma_7_20_one_imp_three_unconditional
#print axioms RelativeFM.SpacesVerified.Lemma720Charts.lemma_7_20_one_imp_three_nonVacuity
#print axioms RelativeFM.SpacesVerified.Lemma65.isNoetherianSpace_representedSpace
#print axioms RelativeFM.SpacesVerified.Lemma65.isClosedImmersion_residueRep
#print axioms RelativeFM.SpacesVerified.Lemma65.isPseudoCoherent_push_unit
#print axioms RelativeFM.SpacesVerified.Lemma65.lemma_6_5_unconditional
#print axioms RelativeFM.SpacesVerified.Lemma65.lemma_6_5_nonVacuity
#print axioms RelativeFM.SpacesVerified.pullTensorBraiding
#print axioms RelativeFM.SpacesVerified.tensorHomDiagonalPerfect
#print axioms RelativeFM.SpacesVerified.exactPairingDqc_unconditional
#print axioms RelativeFM.SpacesVerified.pullQcBraided_unconditional
#print axioms RelativeFM.SpacesVerified.prop_5_12_perfect_unconditional
#print axioms RelativeFM.SpacesVerified.prop_5_12_perfect_nonVacuity_unconditional
#print axioms RelativeFM.SpacesVerified.proposition_5_12_unconditional
#print axioms RelativeFM.SpacesVerified.proposition_5_16_unconditional
#print axioms RelativeFM.SpacesVerified.proposition516Statement_holds_unconditional
#print axioms RelativeFM.SpacesVerified.proposition_5_16_zero_unconditional
#print axioms RelativeFM.SpacesVerified.Duality.pullQcIdIso
#print axioms RelativeFM.SpacesVerified.Duality.selfFibreFstIso
#print axioms RelativeFM.SpacesVerified.Duality.selfFibreSndIso
#print axioms RelativeFM.SpacesVerified.Duality.upperShriekIsoPullQcOfIsEtale
#print axioms RelativeFM.SpacesVerified.Duality.upperShriek_etale_nonVacuity
#print axioms RelativeFM.SpacesVerified.Duality.nonempty_compactification
#print axioms RelativeFM.SpacesVerified.Duality.qcqs_compactification_space
#print axioms RelativeFM.SpacesVerified.Duality.nonempty_rhoData
#print axioms RelativeFM.SpacesVerified.Duality.nagata_nonVacuity
#print axioms RelativeFM.SpacesVerified.coherentPullback
#print axioms RelativeFM.SpacesVerified.coherentEtaleChart
#print axioms RelativeFM.SpacesVerified.dplusCoh_pull_of_isFlat_unconditional
#print axioms RelativeFM.SpacesVerified.dbCohH_pull_of_isFlat_unconditional
#print axioms RelativeFM.SpacesVerified.dplusCoh_of_pull_chart_unconditional
#print axioms RelativeFM.SpacesVerified.dbCohH_of_pull_chart_unconditional
#print axioms RelativeFM.SpacesVerified.coherence_etaleLocal_nonVacuity
#print axioms RelativeFM.SpacesVerified.Section6.proposition312_3_1
#print axioms RelativeFM.SpacesVerified.Section6.proposition312SomeClosed
#print axioms RelativeFM.SpacesVerified.Section6.prop_6_15_1_unconditional
#print axioms RelativeFM.SpacesVerified.Section6.lemma_6_14_unconditional
#print axioms RelativeFM.SpacesVerified.Section6.thm_6_16_fst_of_one_unconditional
#print axioms RelativeFM.SpacesVerified.Section6.thm_6_16_snd_of_one_unconditional
#print axioms RelativeFM.SpacesVerified.Section6.thm_6_16_fst_one_iff_six_unconditional
#print axioms RelativeFM.SpacesVerified.Section6.thm_6_16_snd_one_iff_six_unconditional
#print axioms RelativeFM.SpacesVerified.Section6.corollary_1_4_mp_unconditional
#print axioms RelativeFM.SpacesVerified.closedPointResidue
#print axioms RelativeFM.SpacesVerified.proposition_6_2_unconditional
#print axioms RelativeFM.SpacesVerified.theorem_1_3_unconditional
#print axioms RelativeFM.SpacesVerified.Section6.prop_6_15_2_unconditional
#print axioms RelativeFM.SpacesVerified.Section6.prop_6_15_3_unconditional
#print axioms RelativeFM.SpacesVerified.Section6.thm_6_16_unconditional
#print axioms RelativeFM.SpacesVerified.Section6.theorem_1_5_unconditional
#print axioms RelativeFM.SpacesVerified.Section6.corollary_6_18_unconditional
#print axioms RelativeFM.SpacesVerified.Section6.corollary_1_4_unconditional
#print axioms RelativeFM.SpacesVerified.Section6.proposition_6_8_mpr_unconditional
#print axioms RelativeFM.SpacesVerified.Section6.etalePullbackSheafHom
#print axioms RelativeFM.SpacesVerified.Section6.lemma67Statement
#print axioms RelativeFM.SpacesVerified.Section6.lemma32Statement
#print axioms RelativeFM.SpacesVerified.Section6.lemma_8_3_unconditional
#print axioms RelativeFM.SpacesVerified.Section6.proposition_12_8_unconditional
#print axioms RelativeFM.SpacesVerified.theorem_5_18_unconditional
#print axioms RelativeFM.SpacesVerified.theorem_5_18_nonVacuity
#print axioms RelativeFM.SpacesVerified.lemma_9_5_unconditional
#print axioms RelativeFM.SpacesVerified.proposition_10_5_unconditional
#print axioms RelativeFM.SpacesVerified.Duality.derivedCategoryBPlus_twistedInverseImage_of_isProper
#print axioms RelativeFM.SpacesVerified.Duality.isZero_representedZariskiPullback_iff
#print axioms RelativeFM.SpacesVerified.Duality.coh_iff_isCoherent
#print axioms RelativeFM.SpacesVerified.Duality.coh_representedZariskiPullback_iff
#print axioms RelativeFM.SpacesVerified.Duality.coh_of_iso
#print axioms RelativeFM.SpacesVerified.Duality.dplusCoh_of_iso
#print axioms RelativeFM.SpacesVerified.Duality.dplusCoh_representedDuality_iff
#print axioms RelativeFM.SpacesVerified.Duality.dplusCoh_representedRightAdjoint
#print axioms RelativeFM.SpacesVerified.Duality.dplusCoh_representedRightAdjoint_nonVacuity
#print axioms RelativeFM.SpacesVerified.Duality.exists_isOpenImmersion_isProper_of_isAffine
#print axioms RelativeFM.SpacesVerified.Duality.coherentPullback
#print axioms RelativeFM.SpacesVerified.Duality.exists_siteCompactification_of_isAffine
#print axioms RelativeFM.SpacesVerified.Duality.exists_compactification_dplusCoh_upperShriek
#print axioms RelativeFM.SpacesVerified.Duality.exists_compactification_dplusCoh_upperShriek_nonVacuity
#print axioms RelativeFM.SpacesVerified.Duality.dplusQc_upperShriek
#print axioms RelativeFM.SpacesVerified.Duality.coherentEtaleChart
#print axioms RelativeFM.SpacesVerified.Duality.exists_affine_surjective_chart
#print axioms RelativeFM.SpacesVerified.Duality.exists_noetherian_chart
#print axioms RelativeFM.SpacesVerified.Duality.nonempty_compactification_p_comp_j
#print axioms RelativeFM.SpacesVerified.Duality.dplusCoh_pull_chart_upperShriek
#print axioms RelativeFM.SpacesVerified.Duality.lemma_5_15
#print axioms RelativeFM.SpacesVerified.Duality.lemma_5_15_nonVacuity
#print axioms RelativeFM.SpacesVerified.Reflexive.lemma_8_5_unconditional
#print axioms RelativeFM.SpacesVerified.Reflexive.lemma_8_5_nonVacuity
#print axioms RelativeFM.SpacesVerified.Reflexive.lemma_5_3_pseudoCoherentStatement_unconditional
#print axioms RelativeFM.SpacesVerified.BaseChangeAdjoints.proposition93KernelStatement_unconditional
#print axioms RelativeFM.SpacesVerified.BaseChangeAdjoints.corollary_9_4_unconditional
#print axioms RelativeFM.SpacesVerified.DescentAscent.lemma_10_9_unconditional
#print axioms RelativeFM.SpacesVerified.DescentAscent.proposition_10_12_unconditional
#print axioms RelativeFM.SpacesVerified.DescentAscent.proposition_10_11_one_unconditional
#print axioms RelativeFM.SpacesVerified.DescentAscent.theorem_10_13_one_iff_two_unconditional
#print axioms RelativeFM.SpacesVerified.Duality.isPerfect_of_isFlat_of_isLocallyOfFinitePresentation
#print axioms RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_isEtale_of_isPerfect
#print axioms RelativeFM.SpacesVerified.Duality.upperTimesBaseChange_etale_perfect_nonVacuity
#print axioms RelativeFM.SpacesVerified.Duality.isFiniteType_of_isNoethSepFpHom
#print axioms RelativeFM.SpacesVerified.Duality.lemma_2_21_exists
#print axioms RelativeFM.SpacesVerified.braid_hom_braid_hom
#print axioms RelativeFM.SpacesVerified.reflexMap_comp_map_reflexMap
#print axioms RelativeFM.SpacesVerified.comp_reflexMap
#print axioms RelativeFM.SpacesVerified.isZero_of_iso_biprod
#print axioms RelativeFM.SpacesVerified.isIso_of_isSplitMono_of_iso
#print axioms RelativeFM.SpacesVerified.lemma_8_3_twoImpOne
#print axioms RelativeFM.SpacesVerified.lemma_8_3_full_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_8_3_hypotheses_satisfiable_unconditional
#print axioms RelativeFM.SpacesVerified.exists_representative_isClosedImmersion
#print axioms RelativeFM.SpacesVerified.closedPointFiniteType
#print axioms RelativeFM.SpacesVerified.properPushforwardMinusCoh
#print axioms RelativeFM.SpacesVerified.isPseudoCoherent_push_of_isProper_unconditional
#print axioms RelativeFM.SpacesVerified.remark_2_7_dqc_unconditional
#print axioms RelativeFM.SpacesVerified.Duality.isPerfect_pull_push_of_isPerfect
#print axioms RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_isOpenImmersion_of_isPerfect
#print axioms RelativeFM.SpacesVerified.Duality.upperTimesBaseChange_open_perfect_nonVacuity
#print axioms RelativeFM.SpacesVerified.Duality.nonempty_rhoData_of_isNoethSepFpHom
#print axioms RelativeFM.SpacesVerified.Duality.lemma_2_21_proper_g_exists
#print axioms RelativeFM.SpacesVerified.Duality.lemma_2_21_proper_comp_exists
#print axioms RelativeFM.SpacesVerified.PerfectLocus.fibreCohomologyVanishes_of_isPerfect_baseChange
#print axioms RelativeFM.SpacesVerified.PerfectLocus.exists_away_isPerfect_of_isPerfect_baseChange
#print axioms RelativeFM.SpacesVerified.PerfectLocus.exists_away_isPerfect_nonVacuity
#print axioms RelativeFM.SpacesVerified.PerfectLocus.isPerfect_sections_extension_of_isPerfect_pull
#print axioms RelativeFM.SpacesVerified.PerfectLocus.isPerfect_pull_of_isPerfect_sections_extension
#print axioms RelativeFM.SpacesVerified.PerfectLocus.exists_basicOpen_isPerfect
#print axioms RelativeFM.SpacesVerified.PerfectLocus.isPseudoCoherent_sections_and_isGE
#print axioms RelativeFM.SpacesVerified.PerfectLocus.mem_basicOpen_of_notMem_comap_primeIdealOf
#print axioms RelativeFM.SpacesVerified.PerfectLocus.isOpen_perfectLocus
#print axioms RelativeFM.SpacesVerified.PerfectLocus.isPerfect_pull_perfectLocusι
#print axioms RelativeFM.SpacesVerified.PerfectLocus.range_pointsMap_subset_perfectLocus
#print axioms RelativeFM.SpacesVerified.PerfectLocus.exists_lift_perfectLocusι
#print axioms RelativeFM.SpacesVerified.PerfectLocus.range_pointsMap_subset_perfectLocus_nonVacuity
#print axioms RelativeFM.SpacesVerified.PerfectLocus.exists_isCompact_isOpen_subset_perfectLocus
#print axioms RelativeFM.SpacesVerified.PerfectLocus.exists_isQuasiCompactSpace_lift_isPerfect
#print axioms RelativeFM.SpacesVerified.Duality.isPerfect_pull_push_of_isCompactObject
#print axioms RelativeFM.SpacesVerified.Duality.isCompactObject_and_isWeakTriangulatedGenerator_pull_of_isOpenImmersion
#print axioms RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect_of_isQuasiAffine
#print axioms RelativeFM.SpacesVerified.Duality.isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect
#print axioms RelativeFM.SpacesVerified.Duality.upperTimesBaseChange_flat_perfect_nonVacuity
#print axioms RelativeFM.SpacesVerified.fieldDual
#print axioms RelativeFM.SpacesVerified.lemma61Statement
#print axioms RelativeFM.SpacesVerified.remark_2_6_unconditional
#print axioms RelativeFM.SpacesVerified.remark_2_7_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_12_2_unconditional
#print axioms RelativeFM.SpacesVerified.theorem_12_9_unconditional
#print axioms RelativeFM.SpacesVerified.theorem_1_2_unconditional
#print axioms RelativeFM.SpacesVerified.theorem_12_3_unconditional
#print axioms RelativeFM.SpacesVerified.proposition_10_11_two_unconditional
#print axioms RelativeFM.SpacesVerified.theorem_10_13_unconditional
#print axioms RelativeFM.SpacesVerified.theorem_1_6_unconditional
#print axioms RelativeFM.SpacesVerified.lemma_9_2_unconditional
#print axioms RelativeFM.SpacesVerified.pullTensorComp
#print axioms RelativeFM.SpacesVerified.lemmaA7Statement
#print axioms RelativeFM.SpacesVerified.proposition_9_3_unconditional
#print axioms RelativeFM.SpacesVerified.proposition_9_6_unconditional
#print axioms RelativeFM.SpacesVerified.corollary_12_4_unconditional
#print axioms RelativeFM.SpacesVerified.corollary_12_5_unconditional
#print axioms RelativeFM.SpacesVerified.areFourierMukaiPartners_baseChange_unconditional
#print axioms RelativeFM.SpacesVerified.isUnit_Δ_curveXCubedMinusX
#print axioms RelativeFM.SpacesVerified.isGenusOneCurve_nonVacuity
#print axioms RelativeFM.SpacesVerified.pullUnitComp
#print axioms RelativeFM.SpacesVerified.proposition_11_4_cone_unconditional
#print axioms RelativeFM.SpacesVerified.proposition_11_4_unconditional
