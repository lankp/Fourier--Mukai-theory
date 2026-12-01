/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.BaseChangeAdjoints.Proposition93
import SpacesVerified.BaseChangeAdjoints.Lemma92

/-!
# GL26 Propositions 9.3 and 9.6, unconditional

Guisado Villalgordo–Lank (GL26), §9:

* `proposition_9_3_unconditional`: **Proposition 9.3** (`prop:right_adjoint_pullback`), the
  adjunction `Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K'}` on `D_qc`;
* `proposition_9_6_unconditional`: **Proposition 9.6** (`prop:left_adjoint_pullback`), the
  adjunction `Φ_{L(t')^*K'} ⊣ Φ_{L(t')^*K}` on `D_qc`.

They are `Spaces.BaseChangeAdjoints.prop_9_3_of_lemma_9_2` and `prop_9_6_of_lemma92Statement` with
Lemma 9.2 proved (`lemma_9_2_unconditional`) and every tagged input discharged.  The statements are
those of `Spaces/BaseChangeAdjoints/Proposition93.lean`, with the deviations recorded there: the
quasi-perfectness (and, for 9.6, pseudo-coherence) of `L(t')^*K` over the base change is a
hypothesis, which GL26 derives from `K` (Theorem 6.16, Proposition 6.2, Stacks 08H4, Lemma 5.7).
These adjunctions are `def`s.  Non-vacuity: the identity square of the base space over an affine
Noetherian `S` with `K = 0` (`Spaces.BaseChangeAdjoints`, `NonVacuity.lean`, and
`theorem_5_18_nonVacuity`: `0` is quasi-perfect and pseudo-coherent).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Duality
  RelativeFM.Spaces.Dbcoh RelativeFM.Spaces.Properness RelativeFM.Spaces.BaseChangeAdjoints

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {hZ : B.Contains (⊤_ Scheme.{u})}
  {Y X X' Y' W : Mates.Sp B S hS hZ} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}

/-- **Proposition 9.3** (`prop:right_adjoint_pullback`), unconditional.  On the fibered square
`g' = t' : Y' ⟶ Y`, `f' = g'₁ : Y' ⟶ X'`, `f = f'₁`, `g = t₂` of Setup 2.20, with
`q = g'₂ : Y' ⟶ W`: let the four spaces be Noetherian, `f` proper and flat, `g` quasi-affine, the
base change map `θ` of Lemma 2.13 invertible, `K ∈ D^b_coh(Y)` `f`-perfect and `L(t')^*K`
`g'₁`-quasi-perfect.  Then, with `K' := 𝐑𝓗om(K, f^×𝒪_X)`, `Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K'}` on
`D_qc` (`prop_9_3_of_lemma_9_2` with Lemma 9.2 and every input proved). -/
def proposition_9_3_unconditional (sq : IsPullback g'.hom f'.hom f.hom g.hom)
    (hθ : IsIso ((Mates.lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).theta
      (Mates.commSq_of_isPullback sq)))
    {QY : D B S hS Y.obj ⥤ (Spaces.Dqc Y.obj).FullSubcategory} (adjY : (Spaces.Dqc Y.obj).ι ⊣ QY)
    {QY' : D B S hS Y'.obj ⥤ (Spaces.Dqc Y'.obj).FullSubcategory}
    (adjY' : (Spaces.Dqc Y'.obj).ι ⊣ QY') (q : Y' ⟶ W) (K : (Spaces.Dqc Y.obj).FullSubcategory)
    (hXN : IsNoetherianSpace hZ X.obj) (hYN : IsNoetherianSpace hZ Y.obj)
    (hX'N : IsNoetherianSpace hZ X'.obj) (hY'N : IsNoetherianSpace hZ Y'.obj)
    (hfp : IsProperHom f.hom) (hfl : IsFlatHom f.hom)
    (hg : Statements.IsQuasiAffineHom g.hom) (hK : DbCoh Y.obj K.obj)
    (hKrp : IsRelativelyPerfect f.hom K.obj)
    (hK' : Spaces.IsQuasiPerfect f'.hom ((Spaces.pullQc (tag08F4 B S hS) g'.hom).obj K).obj) :
    transform (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) q.hom f'.hom
        (Mates.isQcqsHom f').qc (Mates.isQcqsHom f').qs
        ((Spaces.pullQc (tag08F4 B S hS) g'.hom).obj K) ⊣
      Spaces.pullQc (tag08F4 B S hS) f'.hom ⋙
        Spaces.tensorQc (tag08F5 B S hS) ((Spaces.pullQc (tag08F4 B S hS) g'.hom).obj
          ((qcHom adjY K).obj ((Mates.upperTimes (tag08FA B S hS) (tag0E55 B S hS) f).obj
            (QuasiPerfectRest.structureQcObj X.obj)))) ⋙
        Spaces.pushQc (tag08FA B S hS) q.hom (Mates.isQcqsHom q).qc (Mates.isQcqsHom q).qs :=
  prop_9_3_of_lemma_9_2 (hassoc := pullTensorAssoc B S hS) (hbraid := pullTensorBraiding B S hS)
    (h08IN := tag08IN B S hS) (hT := tensorHomDiagonalPerfect B S hS) (h06 := tag06UQ B S hS)
    (h08F3 := tag08F3 B S hS) (h0AEC := tag0AEC B S hS) (h0AED := tag0AED B S hS)
    (h0CR4 := tag0CR4 B S hS) (h08FA := tag08FA B S hS) (h08F4 := tag08F4 B S hS)
    (h0E55 := tag0E55 B S hS) (h08F5 := tag08F5 B S hS) (h0A8A := tag0A8A B S hS)
    (hPq := perfectQcoh B S hS) (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS)
    sq hθ adjY adjY' q K (lemma_9_2_unconditional B S hS) hXN hYN hX'N hY'N hfp hfl hg hK hKrp hK'

/-- **Proposition 9.6** (`prop:left_adjoint_pullback`), unconditional.  On the fibered square
`g' = t' : Y' ⟶ Y`, `f' = g'₂ : Y' ⟶ X'`, `f = f'₂ : Y ⟶ X`, `g = t₁ : X' ⟶ X` of Setup 2.20, with
`q = g'₁ : Y' ⟶ W`: let the four spaces be Noetherian, `f` proper and flat, `g` quasi-affine, the
base change map `θ` of Lemma 2.13 invertible, `K ∈ D^b_coh(Y)` `f`-perfect, and `L(t')^*K`
pseudo-coherent and `f'`-quasi-perfect.  Then, with `K' := 𝐑𝓗om(K, f^×𝒪_X)`,
`Φ_{L(t')^*K'} ⊣ Φ_{L(t')^*K}` on `D_qc` (`prop_9_6_of_lemma92Statement` with Lemma 9.2 and every
input proved). -/
def proposition_9_6_unconditional (sq : IsPullback g'.hom f'.hom f.hom g.hom)
    (hθ : IsIso ((Mates.lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).theta
      (Mates.commSq_of_isPullback sq)))
    {QY : D B S hS Y.obj ⥤ (Spaces.Dqc Y.obj).FullSubcategory} (adjY : (Spaces.Dqc Y.obj).ι ⊣ QY)
    {QY' : D B S hS Y'.obj ⥤ (Spaces.Dqc Y'.obj).FullSubcategory}
    (adjY' : (Spaces.Dqc Y'.obj).ι ⊣ QY') (q : Y' ⟶ W) (K : (Spaces.Dqc Y.obj).FullSubcategory)
    (hXN : IsNoetherianSpace hZ X.obj) (hYN : IsNoetherianSpace hZ Y.obj)
    (hX'N : IsNoetherianSpace hZ X'.obj) (hY'N : IsNoetherianSpace hZ Y'.obj)
    (hfp : IsProperHom f.hom) (hfl : IsFlatHom f.hom)
    (hg : Statements.IsQuasiAffineHom g.hom) (hK : DbCoh Y.obj K.obj)
    (hKrp : IsRelativelyPerfect f.hom K.obj)
    (hK' : Spaces.IsQuasiPerfect f'.hom ((Spaces.pullQc (tag08F4 B S hS) g'.hom).obj K).obj)
    (hKpc' : IsPseudoCoherent Y'.obj ((Spaces.pullQc (tag08F4 B S hS) g'.hom).obj K).obj) :
    transform (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) q.hom f'.hom
        (Mates.isQcqsHom f').qc (Mates.isQcqsHom f').qs
        ((Spaces.pullQc (tag08F4 B S hS) g'.hom).obj
          ((qcHom adjY K).obj ((Mates.upperTimes (tag08FA B S hS) (tag0E55 B S hS) f).obj
            (QuasiPerfectRest.structureQcObj X.obj)))) ⊣
      Spaces.pullQc (tag08F4 B S hS) f'.hom ⋙
        Spaces.tensorQc (tag08F5 B S hS) ((Spaces.pullQc (tag08F4 B S hS) g'.hom).obj K) ⋙
        Spaces.pushQc (tag08FA B S hS) q.hom (Mates.isQcqsHom q).qc (Mates.isQcqsHom q).qs :=
  prop_9_6_of_lemma92Statement (hassoc := pullTensorAssoc B S hS)
    (hbraid := pullTensorBraiding B S hS) (h08IN := tag08IN B S hS)
    (hT := tensorHomDiagonalPerfect B S hS) (h06 := tag06UQ B S hS) (h08F3 := tag08F3 B S hS)
    (h0AEC := tag0AEC B S hS) (h0AED := tag0AED B S hS) (h0CR4 := tag0CR4 B S hS)
    (h09JB := tag09JB B S hS) (hGEt := perfectTensorGE B S hS)
    (hpt := perfectTensorPseudoCoherent B S hS) (h0GFD := tag0GFD B S hS)
    (h08FA := tag08FA B S hS) (h08F4 := tag08F4 B S hS) (h0E55 := tag0E55 B S hS)
    (h08F5 := tag08F5 B S hS) (h0A8A := tag0A8A B S hS) (h08FAb := tag08FABound B S hS)
    (htr := qcohTruncLE B S hS) (hPq := perfectQcoh B S hS) (h09M8 := tag09M8 B S hS)
    (hsuppT := supportTriangulated B S hS) sq hθ adjY adjY' q K (lemma_9_2_unconditional B S hS)
    hXN hYN hX'N hY'N hfp hfl hg hK hKrp hK' hKpc'

end RelativeFM.SpacesVerified
