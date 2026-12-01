/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import SpacesVerified.Equivalences.Remark26
import SpacesVerified.ReflexiveLocus
import SpacesVerified.Lemma102
import SpacesVerified.PointsSupport

/-!
# GL26 §10 and §12 with Lemma 9.2 the only premise

The results of GL26 that rest on **Lemma 9.2** (`BaseChangeAdjoints.Lemma92Statement`, open),
with every other premise and every tagged input proved:

* **Proposition 10.11 (2)** (`prop:descent`, `prop:descent2_closed`),
  `proposition_10_11_two_of_lemma_9_2_unconditional`;
* **Theorem 10.13** (`thm:descent_ascent`), `theorem_10_13_of_lemma_9_2_unconditional`, and
  **Theorem 1.6** (`introthm:descent_ascent`), `theorem_1_6_of_lemma_9_2_unconditional`;
* **Lemma 12.2** (`lem:independence_for_rep_with_ff_or_eq`), **Theorem 12.3**
  (`thm:openness_for_equivalence_fullfaithful_dbcoh`), **Theorem 12.9** (`thm:fm_locus_weak_approx`)
  and **Theorem 1.2** (`thm:fm_locus`).

The premises discharged here include Corollary 9.4
(`BaseChangeAdjoints.corollary_9_4_unconditional`), closed points of finite type
(`closedPointFiniteType`), Lemma 2.9 (`PointsSupport.lemma_2_9_unconditional`),
Lemmas 3.2, 6.7 (`Section6.lemma32Statement`, `Section6.lemma67Statement`), Lemma 6.1
(`lemma61Statement`), Corollary 1.4 and Propositions 3.12, 6.2.  The statements are those of
`Spaces/DescentAscent/` and `Spaces/Openness/`.  Non-vacuity: the identities of the base space with
`K = 0` (`setup_hypotheses_satisfiable_unconditional`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.DescentAscent
  RelativeFM.Spaces.Openness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Lemma 12.2** (`lem:independence_for_rep_with_ff_or_eq`), given **Lemma 9.2**:
`Openness.lemma_12_2_of_lemma_9_2` with every other premise and input proved. -/
theorem lemma_12_2_of_lemma_9_2_unconditional
    (h92 : BaseChangeAdjoints.Lemma92Statement (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS)) :
    lemma_12_2Statement B S hS :=
  Openness.lemma_12_2_of_lemma_9_2 (h06 := tag06UQ B S hS) (h08F3 := tag08F3 B S hS)
    (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS) (h0AEC := tag0AEC B S hS)
    (h0AED := tag0AED B S hS) (hPq := perfectQcoh B S hS) (h0E55 := tag0E55 B S hS)
    (h0CR4 := tag0CR4 B S hS) (hassoc := pullTensorAssoc B S hS)
    (hbraid := pullTensorBraiding B S hS) (hT := tensorHomDiagonalPerfect B S hS)
    (h0A8A := tag0A8A B S hS) (h4 := tag08F4 B S hS) (h5 := tag08F5 B S hS) (hFA := tag08FA B S hS)
    (hIN := tag08IN B S hS) (hN := properNoetherian B S hS) (h073B := tag073B B S hS)
    (h073B2 := tag073BTwo B S hS) (hsrc := quasiCompactSource B S hS)
    (h08FAb := tag08FABound B S hS) (hF := flatBaseChange B S hS) (hA := compIsoAgree B S hS)
    (h08IR := tag08IR B S hS) (hTF := torIndependentOfFlat B S hS)
    (hTS := torIndependentSymm B S hS) (hex := flatPullbackExact B S hS)
    (hsupp := flatPullbackSupport B S hS) (hempty := supportEmpty B S hS)
    (h08IKp := properness08IK B S hS) (h08H4 := pseudoCoherentPullback B S hS)
    (h62 := proposition_6_2_unconditional B S hS) (h44 := fun hZ => lemma_4_4_unconditional hZ)
    (h92 := h92) (h312 := Section6.proposition312_3_1 B S hS) (h08IK := tag08IK B S hS)
    (h08HP := tag08HP B S hS) (hqcs := openSubspaceQuasiCompact B S hS)
    (hiso := coherentOfIso B S hS) (hle := tensorIsLE B S hS)
    (hpt := perfectTensorPseudoCoherent B S hS) (h08GK := properness08GK B S hS)
    (hps := properFiniteTypeSupport B S hS) (hft := coherentFiniteType B S hS)
    (hO := structureSheafQcoh B S hS) (hLE := affinePushforwardLE B S hS)
    (hGE := pushforwardGE B S hS) (hGEt := perfectTensorGE B S hS) (hLEt := perfectTensorLE B S hS)
    (hpp := perfectPullback B S hS) (h32 := Section6.lemma32Statement B S hS)
    (hqs := affineQuasiSeparatedYoneda B S hS)
    (h94 := BaseChangeAdjoints.corollary_9_4_unconditional B S hS)

/-- **Theorem 12.9** (`thm:fm_locus_weak_approx`), given **Lemma 9.2**:
`Openness.theorem_12_9_of_lemma_9_2` with every other premise and input proved. -/
theorem theorem_12_9_of_lemma_9_2_unconditional
    (h92 : BaseChangeAdjoints.Lemma92Statement (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS)) :
    theorem_12_9Statement B S hS :=
  Openness.theorem_12_9_of_lemma_9_2 (h06 := tag06UQ B S hS) (h08F3 := tag08F3 B S hS)
    (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS) (h0AEC := tag0AEC B S hS)
    (h0AED := tag0AED B S hS) (hPq := perfectQcoh B S hS) (h0E55 := tag0E55 B S hS)
    (h0CR4 := tag0CR4 B S hS) (hassoc := pullTensorAssoc B S hS)
    (hbraid := pullTensorBraiding B S hS) (hT := tensorHomDiagonalPerfect B S hS)
    (h0A8A := tag0A8A B S hS) (h4 := tag08F4 B S hS) (h5 := tag08F5 B S hS) (hFA := tag08FA B S hS)
    (hIN := tag08IN B S hS) (hN := properNoetherian B S hS) (h073B := tag073B B S hS)
    (h073B2 := tag073BTwo B S hS) (hsrc := quasiCompactSource B S hS)
    (h08FAb := tag08FABound B S hS) (hF := flatBaseChange B S hS) (hA := compIsoAgree B S hS)
    (h08IR := tag08IR B S hS) (hTF := torIndependentOfFlat B S hS)
    (hTS := torIndependentSymm B S hS) (hex := flatPullbackExact B S hS)
    (hsupp := flatPullbackSupport B S hS) (hempty := supportEmpty B S hS)
    (h08IKp := properness08IK B S hS) (h08H4 := pseudoCoherentPullback B S hS)
    (h62 := proposition_6_2_unconditional B S hS) (h44 := fun hZ => lemma_4_4_unconditional hZ)
    (h92 := h92) (h312 := Section6.proposition312_3_1 B S hS) (h08IK := tag08IK B S hS)
    (h08HP := tag08HP B S hS) (hqcs := openSubspaceQuasiCompact B S hS)
    (hiso := coherentOfIso B S hS) (hle := tensorIsLE B S hS)
    (hpt := perfectTensorPseudoCoherent B S hS) (h08GK := properness08GK B S hS)
    (hps := properFiniteTypeSupport B S hS) (hft := coherentFiniteType B S hS)
    (hO := structureSheafQcoh B S hS) (hLE := affinePushforwardLE B S hS)
    (hGE := pushforwardGE B S hS) (hGEt := perfectTensorGE B S hS) (hLEt := perfectTensorLE B S hS)
    (hpp := perfectPullback B S hS) (h32 := Section6.lemma32Statement B S hS)
    (hqs := affineQuasiSeparatedYoneda B S hS)
    (h94 := BaseChangeAdjoints.corollary_9_4_unconditional B S hS)
    (h29 := PointsSupport.lemma_2_9_unconditional (B := B) (S := S) (hS := hS))
    (h312c := Section6.proposition312SomeClosed B S hS) (h67 := Section6.lemma67Statement B S hS)
    (hcomp := fun hZ => quasiAffineComp B (⊤_ Scheme.{u}) hZ) (h0GFD := tag0GFD B S hS)
    (h14 := Section6.corollary_1_4_unconditional (B := B) (S := S) (hS := hS))
    (h61 := lemma61Statement B S hS) (hpush := properPushforwardMinusCoh B S hS)

/-- **Theorem 1.2** (`thm:fm_locus`), given **Lemma 9.2**: `Openness.theorem_1_2_of_lemma_9_2` with
every other premise and input proved. -/
theorem theorem_1_2_of_lemma_9_2_unconditional
    (h92 : BaseChangeAdjoints.Lemma92Statement (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS)) :
    theorem_1_2Statement B S hS :=
  Openness.theorem_1_2_of_lemma_9_2 (h06 := tag06UQ B S hS) (h08F3 := tag08F3 B S hS)
    (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS) (h0AEC := tag0AEC B S hS)
    (h0AED := tag0AED B S hS) (hPq := perfectQcoh B S hS) (h0E55 := tag0E55 B S hS)
    (h0CR4 := tag0CR4 B S hS) (hassoc := pullTensorAssoc B S hS)
    (hbraid := pullTensorBraiding B S hS) (hT := tensorHomDiagonalPerfect B S hS)
    (h0A8A := tag0A8A B S hS) (h4 := tag08F4 B S hS) (h5 := tag08F5 B S hS) (hFA := tag08FA B S hS)
    (hIN := tag08IN B S hS) (hN := properNoetherian B S hS) (h073B := tag073B B S hS)
    (h073B2 := tag073BTwo B S hS) (hsrc := quasiCompactSource B S hS)
    (h08FAb := tag08FABound B S hS) (hF := flatBaseChange B S hS) (hA := compIsoAgree B S hS)
    (h08IR := tag08IR B S hS) (hTF := torIndependentOfFlat B S hS)
    (hTS := torIndependentSymm B S hS) (hex := flatPullbackExact B S hS)
    (hsupp := flatPullbackSupport B S hS) (hempty := supportEmpty B S hS)
    (h08IKp := properness08IK B S hS) (h08H4 := pseudoCoherentPullback B S hS)
    (h62 := proposition_6_2_unconditional B S hS) (h44 := fun hZ => lemma_4_4_unconditional hZ)
    (h92 := h92) (h312 := Section6.proposition312_3_1 B S hS) (h08IK := tag08IK B S hS)
    (h08HP := tag08HP B S hS) (hqcs := openSubspaceQuasiCompact B S hS)
    (hiso := coherentOfIso B S hS) (hle := tensorIsLE B S hS)
    (hpt := perfectTensorPseudoCoherent B S hS) (h08GK := properness08GK B S hS)
    (hps := properFiniteTypeSupport B S hS) (hft := coherentFiniteType B S hS)
    (hO := structureSheafQcoh B S hS) (hLE := affinePushforwardLE B S hS)
    (hGE := pushforwardGE B S hS) (hGEt := perfectTensorGE B S hS) (hLEt := perfectTensorLE B S hS)
    (hpp := perfectPullback B S hS) (h32 := Section6.lemma32Statement B S hS)
    (hqs := affineQuasiSeparatedYoneda B S hS)
    (h94 := BaseChangeAdjoints.corollary_9_4_unconditional B S hS)
    (h29 := PointsSupport.lemma_2_9_unconditional (B := B) (S := S) (hS := hS))
    (h312c := Section6.proposition312SomeClosed B S hS) (h67 := Section6.lemma67Statement B S hS)
    (hcomp := fun hZ => quasiAffineComp B (⊤_ Scheme.{u}) hZ) (h0GFD := tag0GFD B S hS)
    (h14 := Section6.corollary_1_4_unconditional (B := B) (S := S) (hS := hS))
    (h61 := lemma61Statement B S hS) (hpush := properPushforwardMinusCoh B S hS)

/-- **Theorem 12.3** (`thm:openness_for_equivalence_fullfaithful_dbcoh`), given **Lemma 9.2**:
`Openness.theorem_12_3_of` with every other premise and input proved. -/
theorem theorem_12_3_of_lemma_9_2_unconditional
    (h92 : BaseChangeAdjoints.Lemma92Statement (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS)) :
    theorem_12_3Statement (B := B) (S := S) (hS := hS) :=
  Openness.theorem_12_3_of (h06 := tag06UQ B S hS) (h08F3 := tag08F3 B S hS)
    (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS) (h0AEC := tag0AEC B S hS)
    (h0AED := tag0AED B S hS) (hPq := perfectQcoh B S hS) (h0E55 := tag0E55 B S hS)
    (h0CR4 := tag0CR4 B S hS) (hassoc := pullTensorAssoc B S hS)
    (hbraid := pullTensorBraiding B S hS) (hT := tensorHomDiagonalPerfect B S hS)
    (h0A8A := tag0A8A B S hS) (h4 := tag08F4 B S hS) (h5 := tag08F5 B S hS) (hFA := tag08FA B S hS)
    (hIN := tag08IN B S hS) (hN := properNoetherian B S hS) (h073B := tag073B B S hS)
    (h073B2 := tag073BTwo B S hS) (hsrc := quasiCompactSource B S hS)
    (h08FAb := tag08FABound B S hS) (hF := flatBaseChange B S hS) (hA := compIsoAgree B S hS)
    (h08IR := tag08IR B S hS) (hTF := torIndependentOfFlat B S hS)
    (hTS := torIndependentSymm B S hS) (h08IKp := properness08IK B S hS)
    (h08H4 := pseudoCoherentPullback B S hS) (h62 := proposition_6_2_unconditional B S hS)
    (h44 := fun hZ => lemma_4_4_unconditional hZ) (h92 := h92)
    (h312 := Section6.proposition312_3_1 B S hS) (h32 := Section6.lemma32Statement B S hS)
    (hpt := perfectTensorPseudoCoherent B S hS) (h08GK := properness08GK B S hS)
    (hps := properFiniteTypeSupport B S hS) (hft := coherentFiniteType B S hS)
    (hO := structureSheafQcoh B S hS) (hLE := affinePushforwardLE B S hS)
    (hGE := pushforwardGE B S hS) (hGEt := perfectTensorGE B S hS) (hLEt := perfectTensorLE B S hS)
    (hpp := perfectPullback B S hS)
    (h29 := PointsSupport.lemma_2_9_unconditional (B := B) (S := S) (hS := hS))
    (h94 := BaseChangeAdjoints.corollary_9_4_unconditional B S hS)
    (hqs := affineQuasiSeparatedYoneda B S hS) (hempty := supportEmpty B S hS)
    (hex := flatPullbackExact B S hS) (hsupp := flatPullbackSupport B S hS)
    (h08IK := tag08IK B S hS) (h08HP := tag08HP B S hS) (hqcs := openSubspaceQuasiCompact B S hS)
    (hiso := coherentOfIso B S hS) (hle := tensorIsLE B S hS)

/-- **Proposition 10.11 (2)** (`prop:descent`, case `prop:descent2_closed`), given **Lemma 9.2**:
`DescentAscent.proposition_10_11_two_of` with every other premise (Corollary 9.4, closed points
of finite type, Lemma 2.9, Propositions 3.12, 6.2, Lemma 4.4) and input proved. -/
theorem proposition_10_11_two_of_lemma_9_2_unconditional
    (h92 : BaseChangeAdjoints.Lemma92Statement (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS)) :
    Proposition1011TwoStatement B S hS :=
  DescentAscent.proposition_10_11_two_of (h06 := tag06UQ B S hS) (h08F3 := tag08F3 B S hS)
    (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS) (h0AEC := tag0AEC B S hS)
    (h0AED := tag0AED B S hS) (hPq := perfectQcoh B S hS) (h0E55 := tag0E55 B S hS)
    (h0CR4 := tag0CR4 B S hS) (hassoc := pullTensorAssoc B S hS)
    (hbraid := pullTensorBraiding B S hS) (hT := tensorHomDiagonalPerfect B S hS)
    (h0A8A := tag0A8A B S hS) (h4 := tag08F4 B S hS) (h5 := tag08F5 B S hS) (hFA := tag08FA B S hS)
    (hIN := tag08IN B S hS) (hN := properNoetherian B S hS) (h073B := tag073B B S hS)
    (h073B2 := tag073BTwo B S hS) (hsrc := quasiCompactSource B S hS)
    (h08FAb := tag08FABound B S hS) (hF := flatBaseChange B S hS) (hA := compIsoAgree B S hS)
    (h08IR := tag08IR B S hS) (hTF := torIndependentOfFlat B S hS)
    (hTS := torIndependentSymm B S hS) (hex := flatPullbackExact B S hS)
    (hsupp := flatPullbackSupport B S hS) (hempty := supportEmpty B S hS)
    (h08IKp := properness08IK B S hS) (h08H4 := pseudoCoherentPullback B S hS)
    (h62 := proposition_6_2_unconditional B S hS) (h44 := fun hZ => lemma_4_4_unconditional hZ)
    (h92 := h92) (h312 := Section6.proposition312_3_1 B S hS) (h08IK := tag08IK B S hS)
    (h08HP := tag08HP B S hS) (hqcs := openSubspaceQuasiCompact B S hS)
    (hiso := coherentOfIso B S hS) (hle := tensorIsLE B S hS)
    (hpt := perfectTensorPseudoCoherent B S hS) (h08GK := properness08GK B S hS)
    (hps := properFiniteTypeSupport B S hS) (hft := coherentFiniteType B S hS)
    (hO := structureSheafQcoh B S hS) (hLE := affinePushforwardLE B S hS)
    (hGE := pushforwardGE B S hS) (hGEt := perfectTensorGE B S hS) (hLEt := perfectTensorLE B S hS)
    (hpp := perfectPullback B S hS) (hqs := affineQuasiSeparatedYoneda B S hS)
    (h29 := PointsSupport.lemma_2_9_unconditional (B := B) (S := S) (hS := hS))
    (hfin := closedPointFiniteType B S hS)
    (h94 := BaseChangeAdjoints.corollary_9_4_unconditional B S hS)

/-- **Theorem 10.13** (`thm:descent_ascent`), given **Lemma 9.2**: `DescentAscent.theorem_10_13_of`
with every other premise (Corollary 9.4, Lemma 12.2 from Lemma 9.2, closed points of finite
type) and input proved. -/
theorem theorem_10_13_of_lemma_9_2_unconditional
    (h92 : BaseChangeAdjoints.Lemma92Statement (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS)) :
    theorem_10_13Statement B S hS :=
  DescentAscent.theorem_10_13_of (h06 := tag06UQ B S hS) (h08F3 := tag08F3 B S hS)
    (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS) (h0AEC := tag0AEC B S hS)
    (h0AED := tag0AED B S hS) (hPq := perfectQcoh B S hS) (h0E55 := tag0E55 B S hS)
    (h0CR4 := tag0CR4 B S hS) (hassoc := pullTensorAssoc B S hS)
    (hbraid := pullTensorBraiding B S hS) (hT := tensorHomDiagonalPerfect B S hS)
    (h0A8A := tag0A8A B S hS) (h4 := tag08F4 B S hS) (h5 := tag08F5 B S hS) (hFA := tag08FA B S hS)
    (hIN := tag08IN B S hS) (hN := properNoetherian B S hS) (h073B := tag073B B S hS)
    (h073B2 := tag073BTwo B S hS) (hsrc := quasiCompactSource B S hS)
    (h08FAb := tag08FABound B S hS) (hF := flatBaseChange B S hS) (hA := compIsoAgree B S hS)
    (h08IR := tag08IR B S hS) (hTF := torIndependentOfFlat B S hS)
    (hTS := torIndependentSymm B S hS) (hex := flatPullbackExact B S hS)
    (hsupp := flatPullbackSupport B S hS) (hempty := supportEmpty B S hS)
    (h08IKp := properness08IK B S hS) (h08H4 := pseudoCoherentPullback B S hS)
    (h62 := proposition_6_2_unconditional B S hS) (h44 := fun hZ => lemma_4_4_unconditional hZ)
    (h92 := h92) (h312 := Section6.proposition312_3_1 B S hS) (h08IK := tag08IK B S hS)
    (h08HP := tag08HP B S hS) (hqcs := openSubspaceQuasiCompact B S hS)
    (hiso := coherentOfIso B S hS) (hle := tensorIsLE B S hS)
    (hpt := perfectTensorPseudoCoherent B S hS) (h08GK := properness08GK B S hS)
    (hps := properFiniteTypeSupport B S hS) (hft := coherentFiniteType B S hS)
    (hO := structureSheafQcoh B S hS) (hLE := affinePushforwardLE B S hS)
    (hGE := pushforwardGE B S hS) (hGEt := perfectTensorGE B S hS) (hLEt := perfectTensorLE B S hS)
    (hpp := perfectPullback B S hS) (h32 := Section6.lemma32Statement B S hS)
    (hfl := isFlatId B S hS) (hqs := affineQuasiSeparatedYoneda B S hS)
    (h29 := PointsSupport.lemma_2_9_unconditional (B := B) (S := S) (hS := hS))
    (hfin := closedPointFiniteType B S hS)
    (h122 := lemma_12_2_of_lemma_9_2_unconditional B S hS h92)
     (h94 := BaseChangeAdjoints.corollary_9_4_unconditional B S hS)

/-- **Theorem 1.6** (`introthm:descent_ascent`), given **Lemma 9.2**: `DescentAscent.theorem_1_6_of`
with every other premise and input proved. -/
theorem theorem_1_6_of_lemma_9_2_unconditional
    (h92 : BaseChangeAdjoints.Lemma92Statement (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS)) :
    theorem_1_6Statement B S hS :=
  DescentAscent.theorem_1_6_of (h06 := tag06UQ B S hS) (h08F3 := tag08F3 B S hS)
    (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS) (h0AEC := tag0AEC B S hS)
    (h0AED := tag0AED B S hS) (hPq := perfectQcoh B S hS) (h0E55 := tag0E55 B S hS)
    (h0CR4 := tag0CR4 B S hS) (hassoc := pullTensorAssoc B S hS)
    (hbraid := pullTensorBraiding B S hS) (hT := tensorHomDiagonalPerfect B S hS)
    (h0A8A := tag0A8A B S hS) (h4 := tag08F4 B S hS) (h5 := tag08F5 B S hS) (hFA := tag08FA B S hS)
    (hIN := tag08IN B S hS) (hN := properNoetherian B S hS) (h073B := tag073B B S hS)
    (h073B2 := tag073BTwo B S hS) (hsrc := quasiCompactSource B S hS)
    (h08FAb := tag08FABound B S hS) (hF := flatBaseChange B S hS) (hA := compIsoAgree B S hS)
    (h08IR := tag08IR B S hS) (hTF := torIndependentOfFlat B S hS)
    (hTS := torIndependentSymm B S hS) (hex := flatPullbackExact B S hS)
    (hsupp := flatPullbackSupport B S hS) (hempty := supportEmpty B S hS)
    (h08IKp := properness08IK B S hS) (h08H4 := pseudoCoherentPullback B S hS)
    (h62 := proposition_6_2_unconditional B S hS) (h44 := fun hZ => lemma_4_4_unconditional hZ)
    (h92 := h92) (h312 := Section6.proposition312_3_1 B S hS) (h08IK := tag08IK B S hS)
    (h08HP := tag08HP B S hS) (hqcs := openSubspaceQuasiCompact B S hS)
    (hiso := coherentOfIso B S hS) (hle := tensorIsLE B S hS)
    (hpt := perfectTensorPseudoCoherent B S hS) (h08GK := properness08GK B S hS)
    (hps := properFiniteTypeSupport B S hS) (hft := coherentFiniteType B S hS)
    (hO := structureSheafQcoh B S hS) (hLE := affinePushforwardLE B S hS)
    (hGE := pushforwardGE B S hS) (hGEt := perfectTensorGE B S hS) (hLEt := perfectTensorLE B S hS)
    (hpp := perfectPullback B S hS) (h32 := Section6.lemma32Statement B S hS)
    (hfl := isFlatId B S hS) (hqs := affineQuasiSeparatedYoneda B S hS)
    (h29 := PointsSupport.lemma_2_9_unconditional (B := B) (S := S) (hS := hS))
    (hfin := closedPointFiniteType B S hS)
    (h122 := lemma_12_2_of_lemma_9_2_unconditional B S hS h92)
     (h94 := BaseChangeAdjoints.corollary_9_4_unconditional B S hS)

end RelativeFM.SpacesVerified
