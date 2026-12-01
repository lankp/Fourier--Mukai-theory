/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.BaseChangeAdjoints.Proposition93AsStated
import SpacesVerified.BaseChangeAdjoints.Corollary94
import SpacesVerified.BaseChangeAdjoints.Lemma92

/-!
# GL26 Propositions 9.3 and 9.6 with the paper's hypotheses, unconditional

Guisado Villalgordo–Lank (GL26), §9:

* `proposition_9_3_as_stated_unconditional : Proposition93Statement` (**Proposition 9.3**,
  `prop:right_adjoint_pullback`);
* `proposition_9_6_as_stated_unconditional : Proposition96Statement` (**Proposition 9.6**,
  `prop:left_adjoint_pullback`).

They are `Spaces.BaseChangeAdjoints.proposition_9_3` and `proposition_9_6`, with the GL26 hypotheses
(`Spaces/BaseChangeAdjoints/Proposition93AsStated.lean`, where the deviations are recorded), and
with every premise proved: Lemma 9.2 (`lemma_9_2_unconditional`), Proposition 6.2
(`proposition_6_2_unconditional`), Lemma 4.4 (`lemma_4_4_unconditional`), Lemma 5.15
(`Duality.lemma_5_15`), Lemma 5.3 (3) (`lemma_5_3_pseudoCoherentStatement_unconditional`), and every
tagged input.  The general-square forms are `proposition_9_3_unconditional`,
`proposition_9_6_unconditional` (`BaseChangeAdjoints/Proposition93.lean`).  Non-vacuity: Setup 2.20
with `S' = T = h_S` affine Noetherian, `f₁ = f₂ = t = 𝟙` and `K = 0`
(`setup_hypotheses_satisfiable_unconditional`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.BaseChangeAdjoints

open RelativeFM.Spaces RelativeFM.SpacesVerified.Duality RelativeFM.SpacesVerified.Reflexive

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Proposition 9.3** (`prop:right_adjoint_pullback`), with GL26's hypotheses, unconditional:
`Spaces.BaseChangeAdjoints.proposition_9_3` with every premise and input proved. -/
theorem proposition_9_3_as_stated_unconditional :
    Spaces.BaseChangeAdjoints.Proposition93Statement (tag08FA B S hS) (tag0E55 B S hS) :=
  Spaces.BaseChangeAdjoints.proposition_9_3 (hassoc := pullTensorAssoc B S hS)
    (hbraid := pullTensorBraiding B S hS) (h08IN := tag08IN B S hS)
    (hT := tensorHomDiagonalPerfect B S hS) (h06 := tag06UQ B S hS) (h08F3 := tag08F3 B S hS)
    (h0AEC := tag0AEC B S hS) (h0AED := tag0AED B S hS) (h0CR4 := tag0CR4 B S hS)
    (h08FA := tag08FA B S hS) (h08F4 := tag08F4 B S hS) (h0E55 := tag0E55 B S hS)
    (h08F5 := tag08F5 B S hS) (h0A8A := tag0A8A B S hS) (hPq := perfectQcoh B S hS)
    (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS)
    (h08FAb := tag08FABound B S hS) (h08IR := tag08IR B S hS) (hA := compIsoAgree B S hS)
    (h073B := tag073B B S hS) (h073B2 := tag073BTwo B S hS) (hsrc := quasiCompactSource B S hS)
    (htor := torIndependentOfFlat B S hS) (hsymm := torIndependentSymm B S hS)
    (hN := properNoetherian B S hS) (h08IKp := properness08IK B S hS)
    (h08H4 := pseudoCoherentPullback B S hS) (hcoi := coherentOfIso B S hS)
    (hcoz := coherentOfIsZero B S hS) (hO := structureSheafQcoh B S hS)
    (htr := qcohTruncLE B S hS) (h09MB := tag09MB B S hS) (hbd := perfectBoundedAbove B S hS)
    (h0GFH := tag0GFH B S hS) (h0GFI := tag0GFIQuasiPerfect B S hS) (h04NX := tag04NX B S hS)
    (hcounit := openImmersionCounit B S hS) (hres := etaleRestrictionSupport B S hS)
    (hEDS := edsOfComplSubset B S hS) (h08GGu := tag08GGUnit B S hS)
    (hdisj := pullbackDisjoint B S hS) (h0AFJ := tag0AFJ B S hS)
    (h92 := lemma_9_2_unconditional B S hS) (h62 := proposition_6_2_unconditional B S hS)
    (h44 := fun hZ => lemma_4_4_unconditional hZ) (h515 := fun hZ => lemma_5_15 hZ)
    (h53 := lemma_5_3_pseudoCoherentStatement_unconditional)

/-- **Proposition 9.6** (`prop:left_adjoint_pullback`), with GL26's hypotheses, unconditional:
`Spaces.BaseChangeAdjoints.proposition_9_6` with every premise and input proved. -/
theorem proposition_9_6_as_stated_unconditional :
    Spaces.BaseChangeAdjoints.Proposition96Statement (tag08FA B S hS) (tag0E55 B S hS) :=
  Spaces.BaseChangeAdjoints.proposition_9_6 (hassoc := pullTensorAssoc B S hS)
    (hbraid := pullTensorBraiding B S hS) (h08IN := tag08IN B S hS)
    (hT := tensorHomDiagonalPerfect B S hS) (h06 := tag06UQ B S hS) (h08F3 := tag08F3 B S hS)
    (h0AEC := tag0AEC B S hS) (h0AED := tag0AED B S hS) (h0CR4 := tag0CR4 B S hS)
    (h08FA := tag08FA B S hS) (h08F4 := tag08F4 B S hS) (h0E55 := tag0E55 B S hS)
    (h08F5 := tag08F5 B S hS) (h0A8A := tag0A8A B S hS) (hPq := perfectQcoh B S hS)
    (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS)
    (h08FAb := tag08FABound B S hS) (h08IR := tag08IR B S hS) (hA := compIsoAgree B S hS)
    (h073B := tag073B B S hS) (h073B2 := tag073BTwo B S hS) (hsrc := quasiCompactSource B S hS)
    (htor := torIndependentOfFlat B S hS) (hsymm := torIndependentSymm B S hS)
    (hN := properNoetherian B S hS) (h08IKp := properness08IK B S hS)
    (h08H4 := pseudoCoherentPullback B S hS) (hcoi := coherentOfIso B S hS)
    (hcoz := coherentOfIsZero B S hS) (hO := structureSheafQcoh B S hS)
    (htr := qcohTruncLE B S hS) (h09MB := tag09MB B S hS) (hbd := perfectBoundedAbove B S hS)
    (h0GFH := tag0GFH B S hS) (h0GFI := tag0GFIQuasiPerfect B S hS) (h04NX := tag04NX B S hS)
    (hcounit := openImmersionCounit B S hS) (hres := etaleRestrictionSupport B S hS)
    (hEDS := edsOfComplSubset B S hS) (h08GGu := tag08GGUnit B S hS)
    (hdisj := pullbackDisjoint B S hS) (h0AFJ := tag0AFJ B S hS) (h09JB := tag09JB B S hS)
    (hGEt := perfectTensorGE B S hS) (hpt := perfectTensorPseudoCoherent B S hS)
    (h0GFD := tag0GFD B S hS)
    (h92 := lemma_9_2_unconditional B S hS) (h62 := proposition_6_2_unconditional B S hS)
    (h44 := fun hZ => lemma_4_4_unconditional hZ) (h515 := fun hZ => lemma_5_15 hZ)
    (h53 := lemma_5_3_pseudoCoherentStatement_unconditional)

end RelativeFM.SpacesVerified.BaseChangeAdjoints
