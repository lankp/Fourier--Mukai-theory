/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import SpacesVerified.Involution
import SpacesVerified.Theorem13
import SpacesVerified.Theorem518

/-!
# GL26 Lemma 9.5 unconditional, and Corollary 9.4 with Lemma 5.15 the only premise

Guisado Villalgordo–Lank (GL26), §9:

* **Lemma 9.5** (`lem:left_adjoint`), `lemma_9_5_unconditional`: for a span `p₁ : Z ⟶ Y₁`,
  `p₂ : Z ⟶ Y₂` and `K ∈ D_qc(Z)` pseudo-coherent and `p₁`-quasi-perfect, `Φ_{K'} ⊣ Φ_K` on `D_qc`
  with `K' = 𝐑𝓗om(K, p₁^×𝒪_{Y₁})`: `Spaces.BaseChangeAdjoints.lemma_9_5` with every tagged input
  proved (an adjunction, hence a `def`);
* **Corollary 9.4** (`cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh`),
  `corollary_9_4_of_lemma_5_15_unconditional`: `Spaces.BaseChangeAdjoints.corollary_9_4_of_lemma_5_15`
  with Lemma 5.3 (3) (`lemma_5_3_pseudoCoherent_unconditional`), Proposition 6.2
  (`proposition_6_2_unconditional`) and every tagged input proved; the remaining premise is the
  statement of **Lemma 5.15** (`lem:upper_shriek_coherent_cohomology`, `Reflexive.Lemma515Statement`),
  which is not yet proved.

The statements are those of `Spaces/BaseChangeAdjoints/`, with the deviations from GL26 recorded
there.  Non-vacuity: `theorem_5_18_nonVacuity` (`K = 0`) for Lemma 9.5;
`setup_hypotheses_satisfiable_unconditional` (identities of the base space, `K = 0`) for
Corollary 9.4.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Duality RelativeFM.Spaces.QuasiPerfect
  RelativeFM.Spaces.QuasiPerfectRest RelativeFM.Spaces.BaseChangeAdjoints

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Lemma95

variable {hZ : B.Contains (⊤_ Scheme.{u})}

/-- **Lemma 9.5** (`lem:left_adjoint`), unconditional: for a span `p₁ : Z ⟶ Y₁`, `p₂ : Z ⟶ Y₂`
of algebraic spaces with `p₁` quasi-compact quasi-separated and `Y₁` quasi-compact
(`Z = Y₁ ×_S Y₂`, `p₁ = f'₂`, `p₂ = f'₁`), and `K ∈ D_qc(Z)` pseudo-coherent and
`p₁`-quasi-perfect, `Φ_{K'} ⊣ Φ_K` on `D_qc`, with `K' := 𝐑𝓗om(K, p₁^×𝒪_{Y₁})`:
`(E ↦ R(p₁)_*(L(p₂)^*E ⊗^L K')) ⊣ (G ↦ R(p₂)_*(K ⊗^L L(p₁)^*G))`
(`Spaces.BaseChangeAdjoints.lemma_9_5` with every input proved; GL26 assumes `K` relatively
perfect over `Y₁` and deduces the `p₁`-quasi-perfectness taken here as hypothesis). -/
def lemma_9_5_unconditional {Z Y₁ Y₂ : AlgebraicSpaces B S hS} (p₁ : Z ⟶ Y₁) (p₂ : Z ⟶ Y₂)
    {Q : D B S hS Z ⥤ (Spaces.Dqc Z).FullSubcategory} (adjZ : (Spaces.Dqc Z).ι ⊣ Q)
    (K : (Spaces.Dqc Z).FullSubcategory) (hp₁ : IsQcqsHom hZ p₁)
    (hY₁qc : IsQuasiCompactSpace B S hS Y₁.1) (hp₂qc : IsQuasiCompact B S hS p₂.hom)
    (hp₂qs : IsQuasiSeparated B S hS p₂.hom) (hK : Spaces.IsQuasiPerfect p₁ K.obj)
    (hKpc : IsPseudoCoherent Z K.obj) :
    transform (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) p₂ p₁ hp₁.qc hp₁.qs
        ((qcHom adjZ K).obj ((upperTimes (tag08FA B S hS) (tag0E55 B S hS) p₁ hp₁).obj
          (structureQcObj Y₁))) ⊣
      Spaces.pullQc (tag08F4 B S hS) p₁ ⋙ Spaces.tensorQc (tag08F5 B S hS) K ⋙
        Spaces.pushQc (tag08FA B S hS) p₂ hp₂qc hp₂qs :=
  BaseChangeAdjoints.lemma_9_5 (hassoc := pullTensorAssoc B S hS)
    (hbraid := pullTensorBraiding B S hS) (h08F4 := tag08F4 B S hS) (h08F5 := tag08F5 B S hS)
    (h08FA := tag08FA B S hS) (h08IN := tag08IN B S hS) (h0E55 := tag0E55 B S hS)
    (h0CR4 := tag0CR4 B S hS) (h0A8A := tag0A8A B S hS) (h08FAb := tag08FABound B S hS)
    (htr := qcohTruncLE B S hS) (hPq := perfectQcoh B S hS) (h09JB := tag09JB B S hS)
    (hGEt := perfectTensorGE B S hS) (hpt := perfectTensorPseudoCoherent B S hS)
    (hT := tensorHomDiagonalPerfect B S hS) (h06 := tag06UQ B S hS) (h08F3 := tag08F3 B S hS)
    (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS) (h0AEC := tag0AEC B S hS)
    (h0AED := tag0AED B S hS) (h0GFD := tag0GFD B S hS) p₁ p₂ adjZ K hp₁ hY₁qc hp₂qc hp₂qs hK
    hKpc

end Lemma95

variable (B S hS) in
/-- **Corollary 9.4** (`cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh`), given
**Lemma 5.15** (`lem:upper_shriek_coherent_cohomology`), with every other input proved: for
`f₁ : Y₁ ⟶ S'`, `f₂ : Y₂ ⟶ S'` proper flat over a Noetherian `S'` and `K ∈ D_qc(Y₁ ×_{S'} Y₂)`
pseudo-coherent and relatively perfect over `Y₁` and `Y₂`, any right adjoint of `Φ_K` on `D_qc`
maps `D^b_coh(Y₂)` into `D^b_coh(Y₁)` (`Spaces.BaseChangeAdjoints.corollary_9_4_of_lemma_5_15`
with Lemma 5.3 (3), `lemma_5_3_pseudoCoherent_unconditional`, Proposition 6.2,
`proposition_6_2_unconditional`, and all tagged inputs proved). -/
theorem corollary_9_4_of_lemma_5_15_unconditional
    (h515 : ∀ hZ : B.Contains (⊤_ Scheme.{u}), Reflexive.Lemma515Statement hZ (tag08FA B S hS)
      (tag08F4 B S hS) (tag0E55 B S hS) (quasiCompactSource B S hS)) :
    Corollary94Statement B S hS :=
  BaseChangeAdjoints.corollary_9_4_of_lemma_5_15 (hassoc := pullTensorAssoc B S hS)
    (hbraid := pullTensorBraiding B S hS) (h08IN := tag08IN B S hS)
    (hT := tensorHomDiagonalPerfect B S hS) (h06 := tag06UQ B S hS) (h08F3 := tag08F3 B S hS)
    (h0AEC := tag0AEC B S hS) (h0AED := tag0AED B S hS) (h0CR4 := tag0CR4 B S hS)
    (h09JB := tag09JB B S hS) (hGEt := perfectTensorGE B S hS)
    (hpt := perfectTensorPseudoCoherent B S hS) (h08IK := tag08IK B S hS)
    (h08H4 := pseudoCoherentPullback B S hS) (h08HP := tag08HP B S hS) (h08FU := tag08FU2 B S hS)
    (hosqc := openSubspaceQuasiCompact B S hS) (hle := tensorIsLE B S hS)
    (h08GK := properness08GK B S hS) (hps := properFiniteTypeSupport B S hS)
    (hft := coherentFiniteType B S hS) (h08F4 := tag08F4 B S hS)
    (hqcs := quasiCompactSource B S hS) (hN := properNoetherian B S hS)
    (h08IKp := properness08IK B S hS) (h62 := proposition_6_2_unconditional B S hS)
    (hcoi := coherentOfIso B S hS) (hcoz := coherentOfIsZero B S hS)
    (hO := structureSheafQcoh B S hS) (h08F5 := tag08F5 B S hS) (h0A8A := tag0A8A B S hS)
    (h08FAb := tag08FABound B S hS) (htr := qcohTruncLE B S hS) (hPq := perfectQcoh B S hS)
    (h09M8 := tag09M8 B S hS) (h09MB := tag09MB B S hS) (hbd := perfectBoundedAbove B S hS)
    (h0GFH := tag0GFH B S hS) (h0GFI := tag0GFIQuasiPerfect B S hS) (h04NX := tag04NX B S hS)
    (h073B := tag073B B S hS) (hcounit := openImmersionCounit B S hS)
    (hres := etaleRestrictionSupport B S hS) (hsuppT := supportTriangulated B S hS)
    (hEDS := edsOfComplSubset B S hS) (h08GGu := tag08GGUnit B S hS)
    (hdisj := pullbackDisjoint B S hS) (h0AFJ := tag0AFJ B S hS) (h08FA := tag08FA B S hS)
    (h0E55 := tag0E55 B S hS) (h515 := h515)
    (h53 := @fun _ _ _ f hf hXqc _ hE hpc hY hω =>
      lemma_5_3_pseudoCoherent_unconditional f hf hXqc hE hpc hY hω)

end RelativeFM.SpacesVerified
