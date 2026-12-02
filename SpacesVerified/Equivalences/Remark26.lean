/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import SpacesVerified.Equivalences.FieldDual
import SpacesVerified.Theorem13
import SpacesVerified.Openness

/-!
# GL26 Remarks 2.6 and 2.7, unconditional

Guisado Villalgordo–Lank (GL26), §2.1:

* **Remark 2.6** (`rmk:equivalences_induced`), `remark_2_6_unconditional`: for Noetherian algebraic
  spaces `Y₁`, `Y₂` and an exact coproduct-preserving functor `Φ : D_qc(Y₁) ⟶ D_qc(Y₂)`, `Φ` is an
  equivalence iff it restricts to one on `D^-_coh`, iff on `D^b_coh`, iff on `Perf`
  (`Spaces.Equivalences.remark_2_6` with its premises proved: Lemma 6.1,
  `Dbcoh.lemma61Statement_of_lemma_6_1`; Proposition 3.12, `Section6.proposition312SomeClosed`;
  the closed-point step of Theorem 1.3, `closedPointResidue`; duality over a field, `fieldDual`);
* **Remark 2.7** (`rem:rel_perfect_is_free`), all four cases, `remark_2_7_unconditional`
  (`Spaces.Equivalences.remark_2_7` with Remark 2.6, Corollary 1.4, Lemma 6.1 and every input
  proved).

Statements are those of `Spaces/Equivalences/`.  Non-vacuity: `Spaces.Equivalences.nonVacuity_remark_2_6`
(the identity functor of `D_qc` of the base space).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Equivalences

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Lemma 6.1** for `Z = |X|` (`Dbcoh.Lemma61Statement`), unconditional:
`Dbcoh.lemma61Statement_of_lemma_6_1` with its inputs proved. -/
theorem lemma61Statement : Dbcoh.Lemma61Statement B S hS :=
  Dbcoh.lemma61Statement_of_lemma_6_1 (tag08F3 B S hS) (supportedDirectSums B S hS)
    (tag0GFD B S hS) (stepInputs B S hS) (perfectQcohSupported B S hS) (supportTriangulated B S hS)

/-- **Remark 2.6** (`rmk:equivalences_induced`), unconditional: for Noetherian algebraic spaces
`Y₁`, `Y₂` and an exact functor `Φ : D_qc(Y₁) ⟶ D_qc(Y₂)` that preserves coproducts, `Φ` is an
equivalence iff it restricts to an equivalence on `D^-_coh`, iff on `D^b_coh`, iff on `Perf`. -/
theorem remark_2_6_unconditional : remark_2_6Statement (B := B) (S := S) (hS := hS) :=
  Equivalences.remark_2_6 (h61 := lemma61Statement B S hS)
    (h312c := Section6.proposition312SomeClosed B S hS) (hR := closedPointResidue B S hS)
    (hF := fieldDual B S hS) (h0A8G := tag0A8G) (h08F3 := tag08F3 B S hS)
    (hsum := supportedDirectSums B S hS) (h0AED := tag0AED B S hS) (h0GFD := tag0GFD B S hS)
    (h0GFI := tag0GFI B S hS) (hbdd := perfectBoundedAboveSupported B S hS)
    (hPq := perfectQcoh B S hS) (h08HP := tag08HP B S hS) (h073B := tag073B B S hS)
    (hqcs := openSubspaceQuasiCompact B S hS) (hsuppT := supportTriangulated B S hS)
    (h06 := tag06UQ B S hS) (h0AEC := tag0AEC B S hS) (h09M8 := tag09M8 B S hS)
    (h09MB := tag09MB B S hS) (h08IK := properness08IK B S hS) (hiso := coherentOfIso B S hS)
    (h08F4 := tag08F4 B S hS) (h08F5 := tag08F5 B S hS) (h08FA := tag08FA B S hS)
    (hLE := affinePushforwardLE B S hS) (hGE := pushforwardGE B S hS)
    (hO := structureSheafQcoh B S hS) (hGEt := perfectTensorGE B S hS)
    (hLEt := perfectTensorLE B S hS)

/-- **Remark 2.7** (`rem:rel_perfect_is_free`), unconditional: for `f_i : Y_i ⟶ S'` proper
morphisms of Noetherian algebraic spaces and `K ∈ D^-_coh(Y₁ ×_{S'} Y₂)`, if `Φ_K` induces an
equivalence on `D_qc`, `D^-_coh`, `D^b_coh` or `Perf`, then `K` is relatively perfect over each
`Y_i`. -/
theorem remark_2_7_unconditional : remark_2_7Statement (B := B) (S := S) (hS := hS) :=
  Equivalences.remark_2_7 (h26 := remark_2_6_unconditional B S hS)
    (h14 := Section6.isRelativelyPerfect_iff_transformOver_preserves_unconditional (B := B) (S := S)
        (hS := hS))
    (h61 := lemma61Statement B S hS) (hpush := properPushforwardMinusCoh B S hS)
    (h06 := tag06UQ B S hS) (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS)
    (h0AEC := tag0AEC B S hS) (h0AED := tag0AED B S hS) (h08F4 := tag08F4 B S hS)
    (h08F5 := tag08F5 B S hS) (h08FA := tag08FA B S hS)
    (h08H4 := pseudoCoherentPullback B S hS) (h08IK := tag08IK B S hS)
    (h08IKp := properness08IK B S hS) (hPq := perfectQcoh B S hS) (h08HP := tag08HP B S hS)
    (h073B := tag073B B S hS) (hqcs := openSubspaceQuasiCompact B S hS)
    (hiso := coherentOfIso B S hS) (hle := tensorIsLE B S hS)
    (hpt := perfectTensorPseudoCoherent B S hS) (hN := properNoetherian B S hS)
    (hGEt := perfectTensorGE B S hS) (hLEt := perfectTensorLE B S hS)
    (hO := structureSheafQcoh B S hS) (h0E55 := tag0E55 B S hS) (h0CR4 := tag0CR4 B S hS)

end RelativeFM.SpacesVerified
