/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import SpacesVerified.Theorem518

/-!
# GL26 Lemma 9.5, unconditional

Guisado Villalgordo–Lank (GL26), **Lemma 9.5** (`lem:left_adjoint`), `lemma_9_5_unconditional`:
for a span `p₁ : Z ⟶ Y₁`, `p₂ : Z ⟶ Y₂` and `K ∈ D_qc(Z)` pseudo-coherent and `p₁`-quasi-perfect,
`Φ_{K'} ⊣ Φ_K` on `D_qc` with `K' = 𝐑𝓗om(K, p₁^×𝒪_{Y₁})`.  It is
`Spaces.BaseChangeAdjoints.lemma_9_5` (an adjunction, hence a `def`) with every tagged input
proved; the statement is that one, with the deviation from GL26 recorded there (the
`p₁`-quasi-perfectness that GL26 deduces from Corollary 1.4 is the hypothesis).  Non-vacuity:
`theorem_5_18_nonVacuity` (`K = 0`).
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
  {hZ : B.Contains (⊤_ Scheme.{u})}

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

end RelativeFM.SpacesVerified
