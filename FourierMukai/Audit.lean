/-
Copyright (c) 2026 Relative Fourier--Mukai formalization project.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai
import WeakApprox.Theorem11PaperNonVacuity
import WeakApprox.SmallModel
import WeakApprox.SumUniversePreferred

/-!
# Axiom audit

Run `lean FourierMukai/Audit.lean` to print the axioms of the headline declarations.
None depends on `sorryAx`: the tree has no `sorry`.
-/

open RelativeFM

-- Proved (no `sorryAx` expected):
#print axioms RelativeFM.Trinatural.isIso_app_shift
#print axioms RelativeFM.Trinatural.isIso_app_zero
#print axioms RelativeFM.Trinatural.isIso_app_of_distinguished
#print axioms RelativeFM.Trinatural.isoLocus_isTriangulated
#print axioms RelativeFM.Trinatural.isoLocus_isClosedUnderIsomorphisms
#print axioms RelativeFM.FinitelyBuiltBy.mono
#print axioms RelativeFM.isClassicalGenerator_iff
-- Audit: the Type-valued `IsCompact` is uninhabited (`Prelim/CompactnessAudit.lean`):
#print axioms RelativeFM.not_isCompact_of_hasZeroObject
-- Non-vacuity of the additive compactness used by Lemmas 2.4 and 2.5:
#print axioms RelativeFM.isCompactAb_zero
#print axioms RelativeFM.smallRingObject_isCompactAb_and_isPaperGenerator
#print axioms RelativeFM.singlyCompactlyGenerated_smallRingObject
-- Stacks 09SN consequence (`Prelim/Stacks09SN.lean`):
#print axioms RelativeFM.StacksInterface.isZero_of_rightOrthogonal_ofObj_punit_iff
#print axioms RelativeFM.StacksInterface.isLocalizingGenerator_of_tag09SN
-- Lemma 2.4 (`lem:localizing_iff_cpt_gen`), `Prelim/Lemma24.lean`:
#print axioms RelativeFM.ObjectProperty.isLocalizingGenerator_iff_localizingClosure_eq_top
#print axioms RelativeFM.isPaperGenerator_of_isLocalizingGenerator
#print axioms RelativeFM.isLocalizingGenerator_of_isPaperGenerator_of_tag09SN
#print axioms RelativeFM.isPaperGenerator_iff_localizingClosure_eq_top
#print axioms RelativeFM.singlyCompactlyGenerated_iff
#print axioms RelativeFM.isEquivalence_iff_compactRestriction_isEquivalence_of_tag09SN
-- Neeman 1996, Theorem 5.1 (both directions), `Prelim/Neeman51.lean` (used by GL26 Lemma 5.11):
#print axioms RelativeFM.ObjectProperty.isIso_of_postcomp_bijective_of_detectsZero
#print axioms RelativeFM.sumUniverse_isCompactAb_shift
#print axioms RelativeFM.Adjunction.bijective_postcomp_sigmaComparison
#print axioms RelativeFM.Adjunction.preservesColimitsOfShape_of_detects
#print axioms RelativeFM.Adjunction.left_adjoint_additive_of_pretriangulated
#print axioms RelativeFM.Adjunction.preservesColimitsOfShape_of_isCompactAb
#print axioms RelativeFM.Adjunction.preservesColimitsOfShape_iff
#print axioms RelativeFM.Adjunction.preservesColimitsOfShape_iff_of_singlyCompactlyGenerated
#print axioms RelativeFM.Trinatural.id
#print axioms RelativeFM.Trinatural.comp
#print axioms RelativeFM.isIso_app_of_retract
#print axioms RelativeFM.Trinatural.isoLocus_isStableUnderRetracts
#print axioms RelativeFM.Trinatural.isIso_of_isClassicalGenerator
#print axioms RelativeFM.isIso_app_coproduct
#print axioms RelativeFM.Trinatural.isIso_app_coprod
#print axioms RelativeFM.mate_eq_mateEquiv
#print axioms RelativeFM.isIso_mate_iff
#print axioms RelativeFM.Adjunction.twist
#print axioms RelativeFM.Bicategorical.twist
#print axioms RelativeFM.unitsComparisonIso_spec
#print axioms RelativeFM.Adjunction.existsUnique_twist_eq
#print axioms RelativeFM.representablyFullyFaithful_iff
#print axioms RelativeFM.adjunction_isEquivalence_tfae
-- GL26 Definition 7.7 and Lemma 7.8, the double categories of adjunctions and the mate
-- isomorphism (`Prelim/MatesDouble.lean`):
#print axioms RelativeFM.lAdj
#print axioms RelativeFM.rAdj
#print axioms RelativeFM.lAdjIsoRAdj
#print axioms RelativeFM.mateEquiv_sqHComp
#print axioms RelativeFM.mateEquiv_sqVComp
#print axioms RelativeFM.lAdjIsoRAdjCat
-- GL26 §7.2, Lemmas 7.12, 7.13, 7.15, 7.17 (`Prelim/BaseChangeMates.lean`):
#print axioms RelativeFM.BaseChangeMates.PullPushData.conjugateEquiv_lam
#print axioms RelativeFM.BaseChangeMates.PullPushData.thetaLeftMate_eq_theta
#print axioms RelativeFM.BaseChangeMates.PullPushData.isIso_theta_of_isIso_xi
#print axioms RelativeFM.BaseChangeMates.PullPushData.betaLeftMate_eq_beta
#print axioms RelativeFM.BaseChangeMates.PullPushData.theta_vert_comp
#print axioms RelativeFM.BaseChangeMates.PullPushData.xi_vert_comp
#print axioms RelativeFM.BaseChangeMates.constPullPushData
#print axioms RelativeFM.BaseChangeMates.constPullPushData_isIso_theta
-- GL26 Lemmas 6.11, 10.1, 10.2 in the cube of Setup 2.20 (`Scheme/FMCube.lean`):
#print axioms RelativeFM.FMCube.lemma_6_11
#print axioms RelativeFM.FMCube.lemma_10_1
#print axioms RelativeFM.FMCube.lemma_10_2
#print axioms RelativeFM.FMCube.lemma_10_2'
#print axioms RelativeFM.FMCube.lemma_10_2_iso
#print axioms RelativeFM.FMCube.constFMCube_flatBaseChangeLeft
#print axioms RelativeFM.FMCube.constFMCube_flatBaseChangeRight
#print axioms RelativeFM.FMCube.constFMCube_projectionFormula
-- GL26 §7.2 wired into `Scheme/Duality.lean` (`Scheme/DualityMates.lean`):
#print axioms RelativeFM.DualityMates.BaseChangeCoherenceData.pushComp_hom_eq
#print axioms RelativeFM.DualityMates.BaseChangeCoherenceData.subsingleton
#print axioms RelativeFM.DualityMates.DerivedPseudofunctorInput.lemma_7_12
#print axioms RelativeFM.DualityMates.DerivedPseudofunctorInput.coherence
#print axioms RelativeFM.DualityMates.DerivedPseudofunctorInput.coherence_eq
#print axioms RelativeFM.DualityMates.DerivedPseudofunctorInput.lemma_7_15
#print axioms RelativeFM.DualityMates.DerivedPseudofunctorInput.lemma_7_17_theta
#print axioms RelativeFM.DualityMates.DerivedPseudofunctorInput.lemma_7_17_lowerStarUpperCross
#print axioms RelativeFM.DualityMates.trivialInput
#print axioms RelativeFM.DualityMates.trivialInput_isIso_theta
#print axioms RelativeFM.mates_hom_square
#print axioms RelativeFM.mates_hom_square_eq_mate
#print axioms RelativeFM.mate_eq_tfae
#print axioms RelativeFM.unit_isMate
#print axioms RelativeFM.counit_isMate
#print axioms RelativeFM.mateEquiv_trans_mateEquiv
#print axioms RelativeFM.conjugateEquiv_comp_of_eq
#print axioms RelativeFM.Trinatural.isIso_iff_of_precomp_essentiallyDense₀
#print axioms RelativeFM.isEquivalence_iff_compactRestriction_isEquivalence
#print axioms RelativeFM.Adjunction.isCompactAb_leftAdjoint_obj
#print axioms RelativeFM.Trinatural.ofNatTrans
#print axioms RelativeFM.Trans.areMates_tfae_isTransAdjunction
#print axioms RelativeFM.Trans.instBicategory
#print axioms RelativeFM.Trans.instStrict
#print axioms RelativeFM.Trans.forget
#print axioms RelativeFM.Trans.forget_map₂_injective
#print axioms RelativeFM.Trans.TwoCellData.eq_ofBicategory
#print axioms RelativeFM.Trans.TwoCellData.ofBicategory_isOverCat
#print axioms RelativeFM.Trans.IsTransnatural.hcomp
#print axioms RelativeFM.Trans.isTransAdjunction_iff
#print axioms RelativeFM.Trans.areMates_tfae
#print axioms RelativeFM.Trans.existsUnique_isAdjunctionInTrans
#print axioms RelativeFM.Trans.isAdjunctionInTrans_id
#print axioms RelativeFM.Trans.nonempty_transadjunction_transequivalence_id
#print axioms RelativeFM.Trans.isAdjunctionInTrans_ofId
#print axioms RelativeFM.Trans.existsUnique_isTransAdjunction
#print axioms RelativeFM.Trans.isLeftAdjoint_iff_exists_isTransAdjunction
#print axioms RelativeFM.Trans.isEquivalence_iff_exists_isTransnatural
-- GL26 Definitions B.8, B.9, the 2-category `Triang` (`Prelim/TriangTwoCategory.lean`):
#print axioms RelativeFM.Triang.instBicategory
#print axioms RelativeFM.Triang.forget
#print axioms RelativeFM.Triang.forget_faithful
#print axioms RelativeFM.Triang.adjunctionOfCommShift
#print axioms RelativeFM.Triang.Adjunction.toCat
#print axioms RelativeFM.Triang.isAdjunctionInTriang_iff
#print axioms RelativeFM.Triang.nonempty_triangCat
#print axioms RelativeFM.Triang.nonempty_adjunction
-- GL26 Lemma C.1 in a bicategory and in `Triang` (`Prelim/AdjunctionUnitsBicategory.lean`):
#print axioms RelativeFM.Bicategorical.unitsComparison_eq_conjugateEquiv
#print axioms RelativeFM.Bicategorical.unit_eq_iff
#print axioms RelativeFM.Bicategorical.counit_eq_iff
#print axioms RelativeFM.Bicategorical.unit_comp_whiskerLeft_unitsComparison
#print axioms RelativeFM.Bicategorical.unitsComparison_whiskerRight_comp_counit
#print axioms RelativeFM.Bicategorical.unitsComparisonIso_spec
#print axioms RelativeFM.Triang.twist_and_unitsComparisonIso_spec
#print axioms RelativeFM.Triang.unitsComparison_τ
#print axioms RelativeFM.Adjunction.twist_commShift
#print axioms RelativeFM.Adjunction.unitsComparison_commShift
-- GL26 Lemmas 7.4, 7.6, 7.9 in a bicategory and in `Triang` (`Prelim/MatesBicategory.lean`):
#print axioms RelativeFM.Bicategorical.mateEquiv_eq_iff_unitSquare
#print axioms RelativeFM.Bicategorical.mateEquiv_eq_iff_counitSquare
#print axioms RelativeFM.Bicategorical.mateEquiv_eq_tfae
#print axioms RelativeFM.Bicategorical.mateEquiv_trans_mateEquiv
#print axioms RelativeFM.Bicategorical.conjugateEquiv_comp_of_eq
#print axioms RelativeFM.Triang.mateEquiv_τ
#print axioms RelativeFM.Triang.conjugateEquiv_τ
#print axioms RelativeFM.Triang.mateEquiv_eq_tfae
#print axioms RelativeFM.Triang.mateEquiv_trans_mateEquiv
#print axioms RelativeFM.Triang.conjugateEquiv_comp_of_eq
-- GL26 Lemma-Definition 7.10 in a bicategory and in `Triang`
-- (`Prelim/AdjointEquivalenceBicategory.lean`):
#print axioms RelativeFM.Bicategorical.postcompAdjunction
#print axioms RelativeFM.Bicategorical.representablyFullyFaithful_left_iff_isIso_unit
#print axioms RelativeFM.Bicategorical.representablyFullyFaithful_right_iff_isIso_counit
#print axioms RelativeFM.Bicategorical.leftComparison_eq_conjugateEquiv_symm
#print axioms RelativeFM.Bicategorical.unit_comp_leftComparison_whiskerRight
#print axioms RelativeFM.Bicategorical.whiskerLeft_leftComparison_comp_counit
#print axioms RelativeFM.Bicategorical.adjunction_isEquivalence_tfae
#print axioms RelativeFM.Triang.adjunction_isEquivalence_tfae
-- GL26 Lemma 7.2(1), Remark 7.5(1) (`Prelim/MatesBicategory.lean`) and Lemma 7.11
-- (`Prelim/AdjointEquivalenceBicategory.lean`, `Prelim/MatesCalculus.lean`):
#print axioms RelativeFM.Bicategorical.homEquiv₂_homEquiv₁_eq_homEquiv₁_homEquiv₂
#print axioms RelativeFM.Bicategorical.mateEquiv_eq_homEquiv₁_homEquiv₂
#print axioms RelativeFM.Bicategorical.mateEquiv_id_eq_unit
#print axioms RelativeFM.Bicategorical.mateEquiv_counit_eq_id
#print axioms RelativeFM.Bicategorical.isIso_conjugateEquiv_iff
#print axioms RelativeFM.Bicategorical.conjugateEquiv_inv_eq_inv
#print axioms RelativeFM.Bicategorical.isIso_mateEquiv
#print axioms RelativeFM.Bicategorical.isIso_mateEquiv_symm
#print axioms RelativeFM.Bicategorical.isIso_mateEquiv_iff
#print axioms RelativeFM.Bicategorical.IsEquivalence.exists_leftAdjoint
#print axioms RelativeFM.Bicategorical.isIso_mateEquiv_iff_of_isEquivalence
#print axioms RelativeFM.isIso_conjugateEquiv_iff
#print axioms RelativeFM.conjugateEquiv_inv_eq_inv
#print axioms RelativeFM.isIso_mate_iff_of_isEquivalence
-- GL26 Lemma B.4 from Lemma 7.4, Lemma B.10(1) uniqueness (`Prelim/AppendixB.lean`):
#print axioms RelativeFM.Trans.counitTransnatural_iff_counitSquare
#print axioms RelativeFM.Trans.unitTransnatural_iff_unitSquare
#print axioms RelativeFM.Trans.homSquare_iff_homLadder
#print axioms RelativeFM.unitTransnatural_commShiftIso
#print axioms RelativeFM.existsUnique_unitTransnatural
#print axioms RelativeFM.isTrinatural_iff
#print axioms RelativeFM.isTrinatural_tfae
#print axioms RelativeFM.natTransCommShift_of_one
#print axioms RelativeFM.isTriangulated_rightAdjoint_and_isTrinatural
#print axioms RelativeFM.commShift_eq_rightAdjointCommShift_of_isTrinatural_unit
#print axioms RelativeFM.commShiftIso_inv_eq_mate_of_isTrinatural_unit
#print axioms RelativeFM.isEquivalence_iff_exists_isTrinatural
#print axioms RelativeFM.lemma_2_25
#print axioms RelativeFM.Noetherian.lemma_2_25Statement_proved
#print axioms RelativeFM.AffineDiagonalContext.affine_lemma_2_25
#print axioms RelativeFM.DerivedDiagonalInput.identityIso
#print axioms RelativeFM.DiagonalFunctorialityInput.identityTransformIso

#print axioms RelativeFM.RegularCompact.ringObject_isCompactAb
#print axioms RelativeFM.RegularCompact.affine_satisfiesPaperWA
#print axioms RelativeFM.RegularCompact.principalSupported_satisfiesPaperWA
#print axioms RelativeFM.RegularCompact.neemanWeakApproximability_spec
#print axioms RelativeFM.Recollement.JUpperConstruction.adjunction
#print axioms RelativeFM.Recollement.JUpperConstruction.jStarAdjOfIShriek
#print axioms RelativeFM.Recollement.JUpperConstruction.affineRecollementInputOfIShriek
#print axioms RelativeFM.Recollement.JUpperConstruction.affineRecollementInputOfStacks0E55
#print axioms RelativeFM.Recollement.JUpperConstruction.affineRecollementInputOfExactCoextension

-- Wave 3: open/closed glue without per-package completion (`Scheme/OpenClosedCompletion.lean`)
#print axioms RelativeFM.OpenClosedCompletionW3.exists_changeGenerator
#print axioms RelativeFM.OpenClosedCompletionW3.tStructureEquivalent_of_inPreferredClass
#print axioms RelativeFM.OpenClosedCompletionW3.OpenClosedFrame.exists_paperData
#print axioms RelativeFM.OpenClosedCompletionW3.compact_open_closed_glue_of_frameInput
#print axioms RelativeFM.OpenClosedCompletionW3.neemanSupported_of_qcqs_of_frameInput
#print axioms RelativeFM.KoszulInputs.not_koszulScalarSupportInput
#print axioms RelativeFM.KoszulInputs.scalarConeData_isSupported
#print axioms RelativeFM.KoszulInputs.scalarConeData_le_zero
#print axioms RelativeFM.KoszulInputs.idealSupportedCoproductInput
#print axioms RelativeFM.KoszulInputs.idealSupportedCompactnessInput
#print axioms RelativeFM.Neeman32Inputs.smallAffine_neeman_3_2_i
#print axioms RelativeFM.Neeman32Inputs.affine_neeman_3_2_i
#print axioms RelativeFM.Neeman32Inputs.affine_neeman_3_2_ii
-- Wave 5 (neeman-prune): endpoints that took Neeman 3.2(i) inputs (large model: no input; small:
-- Stacks 09SR)
#print axioms RelativeFM.affineCompactHomZeroAtTop
#print axioms RelativeFM.compact_iff_dbcoh
#print axioms RelativeFM.AffineNeemanEndpointM3.small_affine_regularGenerator_package
#print axioms RelativeFM.Stacks07LT.M4.compactToPerfectInput_unconditional
#print axioms RelativeFM.KoszulInputs.isLeftAdjoint_affineDZIdealι
#print axioms RelativeFM.KoszulConeSwap.coneSwapIso
#print axioms RelativeFM.KoszulFiniteInputs.IsScalarCone.swap
#print axioms RelativeFM.KoszulFiniteInputs.koszulList_power_coprod
#print axioms RelativeFM.KoszulFiniteInputs.koszulList_detects_zero
#print axioms RelativeFM.FiniteKoszulM1.koszulPowerCoprodInput
#print axioms RelativeFM.StacksInterface.koszulDetectionInput
#print axioms RelativeFM.IdealNeemanM1.satisfiesPaperWA_idealSupported
#print axioms RelativeFM.NeemanAffineSupport.satisfiesPaperWA_idealSupported
#print axioms RelativeFM.NeemanAffineSupport.satisfiesPaperWA_of_fg
-- Wave 6 (vacuity-refutations): F1--F3 of `results/OPEN_INPUTS.md` §0, proved false in the tree
#print axioms RelativeFM.VacuityF1.not_hasCoproducts_affineD
#print axioms RelativeFM.VacuityF1.isEmpty_affineDerivedCoproducts
#print axioms RelativeFM.VacuityF1.affine_theorem_1_1_unconditional_hypotheses_false
#print axioms RelativeFM.VacuityF1.affine_theorem_1_1_stacks07LT_hypotheses_false
#print axioms RelativeFM.VacuityF2.not_isGenerator_of_isCompactAb_int
#print axioms RelativeFM.VacuityF2.isEmpty_weakApproximationData_int
#print axioms RelativeFM.VacuityF2.not_satisfiesWA_int
#print axioms RelativeFM.VacuityF2.isEmpty_setupMainMinimal_int
#print axioms RelativeFM.VacuityF2.isCompactAb_affineQhComparison_inverse
#print axioms RelativeFM.VacuityF2.smallPerf_of_isCompactAb
#print axioms RelativeFM.VacuityF2.not_isGenerator_of_isCompactAb_smallInt
#print axioms RelativeFM.VacuityF2.isEmpty_weakApproximationData_smallInt
#print axioms RelativeFM.VacuityF2.not_satisfiesWA_smallInt
#print axioms RelativeFM.VacuityF2.isEmpty_setupMainMinimal_smallInt
#print axioms RelativeFM.VacuityF2.affine_theorem_1_1_small_hypotheses_false_int
#print axioms RelativeFM.VacuityF3.not_quasiCoherent_isClosedUnderSubobjects_spec_int
#print axioms RelativeFM.VacuityF3.not_quasicoherentSerreInput_spec_int
#print axioms RelativeFM.VacuityF3.not_quasicoherentStrongClosureInput_spec_int
-- LP26 Theorem 1.1 with the paper's hypotheses (wave 6, `WeakApprox/Theorem11Paper.lean`):
#print axioms RelativeWeakApprox.CompactTStructureW6.compactTStructure_le_zero
#print axioms RelativeWeakApprox.WABoundsW6.bnp_3_10_1
#print axioms RelativeWeakApprox.WABoundsW6.ge_of_hom_vanishing
#print axioms RelativeWeakApprox.PaperHypothesesW6.inPreferredClass_of_paperData
#print axioms RelativeWeakApprox.PaperHypothesesW6.bnp310Input_of_tag09SR
#print axioms RelativeWeakApprox.PaperHypothesesW6.exists_paperSetupMainMinimal
#print axioms RelativeWeakApprox.PaperHypothesesW6.theorem_1_1_paper
#print axioms RelativeWeakApprox.PaperHypothesesW6.NonVacuity.theorem_1_1_paper_zero
#print axioms RelativeWeakApprox.PaperHypothesesW6.NonVacuity.theorem_1_1_paper_affine
-- Direct sums indexed by a universe `w` independent of the Hom universe (wave 8,
-- `WeakApprox/SumUniverse*.lean`, `WeakApprox/SmallModel.lean`):
#print axioms RelativeWeakApprox.SumUniverse.isCompactAb_iff
#print axioms RelativeWeakApprox.SumUniverse.isCompactAb_functor_obj_iff
#print axioms RelativeWeakApprox.SumUniverse.coprod_eq
#print axioms RelativeWeakApprox.SumUniverse.envelope_eq
#print axioms RelativeWeakApprox.SumUniverse.satisfiesPaperWA_iff
#print axioms RelativeWeakApprox.SumUniverse.isClassicalGeneratorOnCompacts_iff
#print axioms RelativeWeakApprox.SumUniverse.exists_triangulatedEquivalence_of_locallySmall
#print axioms RelativeWeakApprox.SumUniverse.satisfiesPaperWA_iff_of_equivalence
#print axioms RelativeWeakApprox.SumUniverse.isPaperGenerator_functor_obj_iff
#print axioms RelativeWeakApprox.SumUniverse.Recollement.transport
#print axioms RelativeWeakApprox.SumUniverse.inPreferredClass_iff
#print axioms RelativeWeakApprox.SumUniverse.inPreferredClass_transport
#print axioms RelativeWeakApprox.PaperHypothesesW6.NonVacuity.zeroSub_satisfiesPaperWA_univ
-- Seidel–Thomas, Proposition 2.10 (the twist along a spherical object),
-- `FourierMukai/SphericalTwist/`
#print axioms RelativeFM.SphericalTwist.moduleEndLeft
#print axioms RelativeFM.SphericalTwist.exists_dual_family
#print axioms RelativeFM.SphericalTwist.bijective_comp_of_iso
#print axioms RelativeFM.SphericalTwist.hom_shift_neg_one_eq_zero
#print axioms RelativeFM.SphericalTwist.hom_eq_zero_of_distTriang
#print axioms RelativeFM.SphericalTwist.isIso_of_spanning
#print axioms RelativeFM.SphericalTwist.isEquivalence_of_spanning
#print axioms RelativeFM.SphericalTwist.EvaluationData.exists_iso_twist
#print axioms RelativeFM.SphericalTwist.EvaluationData.isEquivalence_of_isSphericalFamily
#print axioms RelativeFM.SphericalTwist.isIso_shift_of_ne_zero
#print axioms RelativeFM.SphericalTwist.shiftHom_ne_zero
#print axioms RelativeFM.SphericalTwist.exists_comp_shiftHom
#print axioms RelativeFM.SphericalTwist.exists_shiftHom_comp
#print axioms RelativeFM.SphericalTwist.hom_shift_eq_zero
#print axioms RelativeFM.SphericalTwist.isSphericalFamily_shift
#print axioms RelativeFM.SphericalTwist.isEquivalence_twist
#print axioms RelativeFM.SphericalTwist.isEquivalence_twist_of_linear
#print axioms RelativeFM.SphericalTwist.existsUnique_desc_of_isColimit
#print axioms RelativeFM.SphericalTwist.NonVacuity.exists_finset_forall_eq_sum_comp
#print axioms RelativeFM.SphericalTwist.NonVacuity.evaluationDataZero
#print axioms RelativeFM.SphericalTwist.NonVacuity.isEquivalence_id_of_spanning
-- index of GL26 by paper number, `FourierMukai/Index/GL26.lean`
#print axioms GL26.lemma_7_4
#print axioms GL26.lemma_2_3_one_coproduct
#print axioms GL26.lemma_2_3_one_cofactor
#print axioms GL26.lemma_2_3_two_triangulated
#print axioms GL26.lemma_2_3_two_coproduct
#print axioms GL26.lemma_2_3_two_summand
#print axioms GL26.lemma_2_3_three
#print axioms GL26.lemma_2_5
#print axioms GL26.lemma_7_2_one
#print axioms GL26.lemma_7_2_two
#print axioms GL26.lemma_7_2_two_rightMate
#print axioms GL26.lemma_7_2_two_leftMate
#print axioms GL26.definition_7_3_mates
#print axioms GL26.definition_7_3_conjugates
#print axioms GL26.lemma_7_4
#print axioms GL26.lemma_7_4_cat
#print axioms GL26.remark_7_5_unit
#print axioms GL26.remark_7_5_counit
#print axioms GL26.lemma_7_6
#print axioms GL26.definition_7_7_lAdj
#print axioms GL26.definition_7_7_rAdj
#print axioms GL26.lemma_7_8
#print axioms GL26.lemma_7_9_id
#print axioms GL26.lemma_7_9_comp
#print axioms GL26.lemma_definition_7_10
#print axioms GL26.lemma_7_11_one
#print axioms GL26.lemma_7_11_one_inv
#print axioms GL26.lemma_7_11_two
#print axioms GL26.lemma_7_11_three
#print axioms GL26.lemma_B_2
#print axioms GL26.lemma_B_2_strict
#print axioms GL26.lemma_B_2_faithful
#print axioms GL26.lemma_B_2_unique
#print axioms GL26.definition_B_3_transadjunction
#print axioms GL26.definition_B_3_transequivalence
#print axioms GL26.lemma_B_4
#print axioms GL26.lemma_B_4_unitCounit
#print axioms GL26.lemma_B_5_one
#print axioms GL26.lemma_B_5_one_existsUnique
#print axioms GL26.lemma_B_5_one_existsUnique_bicategory
#print axioms GL26.lemma_B_5_two
#print axioms GL26.definition_B_6
#print axioms GL26.lemma_B_7
#print axioms GL26.lemma_B_7_natTrans
#print axioms GL26.definition_B_8
#print axioms GL26.definition_B_9
#print axioms GL26.lemma_B_10_one
#print axioms GL26.lemma_B_10_one_unique
#print axioms GL26.lemma_B_10_one_mate
#print axioms GL26.lemma_B_10_two
#print axioms GL26.lemma_C_1_one
#print axioms GL26.lemma_C_1_two
-- index of the results of the literature, `FourierMukai/Index/Literature.lean`
#print axioms SeidelThomas.proposition_2_10
#print axioms SeidelThomas.proposition_2_10_linear
-- Stacks 09SR and 09SN are discharged from AxiomMath/Stacks in the `Spaces` library
-- (not a default target, so not imported here): the `#print axioms` lines for
-- `RelativeFM.Spaces.Stacks.{tag09SRPaper, tag09SN, theorem_1_1, lemma_2_4, lemma_2_5,
-- smallAffine_neeman_3_2_i, ...}` are at the end of
-- `Spaces/Stacks/{Bridges,Tags,Corollaries}.lean`.
