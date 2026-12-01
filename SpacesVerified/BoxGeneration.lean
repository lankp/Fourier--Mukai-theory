/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces
import SpacesVerified.BaseChange
import SpacesVerified.Conservative
import SpacesVerified.Discharge
import SpacesVerified.InternalHom
import SpacesVerified.LP26Inputs
import SpacesVerified.QuasiPerfect
import SpacesVerified.Supported
import StacksFrontier.AlgebraicGeometry.Spaces.Affine
import StacksFrontier.AlgebraicGeometry.Spaces.AffineOverAffineFpqcDescent
import StacksFrontier.AlgebraicGeometry.Spaces.DescendingProperties.Separated
import StacksFrontier.AlgebraicGeometry.Spaces.DirectImageSpecFactorization
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleMorphisms
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteMorphismSeparated
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.QuasiCompact
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.QuasiFinite
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.ResolutionPropertyQuasiAffine
import StacksFrontier.AlgebraicGeometry.Spaces.PointsAndCoverings.SpecialCoverings
import StacksFrontier.AlgebraicGeometry.Spaces.Pushouts.DerivedPushoutEtaleBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiAffineCanonicalFactorization
import StacksFrontier.AlgebraicGeometry.Spaces.SeparatedVariants
import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveFpqcLocalAtTarget
import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveOnPoints
import StacksFrontier.AlgebraicGeometry.Spaces.ZariskiMainTheoremQuasiFinite

/-!
# Box products of compact generators, unconditional: GL26 Lemma 5.4 in general

Guisado Villalgordo–Lank (GL26), §5, **Lemma 5.4** (`lem:neeman2023cor5_10`): for morphisms
`f_i : Y_i ⟶ T` of quasi-compact quasi-separated algebraic spaces and compact generators `P_i`
of `D_qc(Y_i)`, `Lg₁^*P₁ ⊗^L Lg₂^*P₂` is a compact generator of `D_qc(Y₁ ×_T Y₂)`.

* The tagged input `EtaleBaseChangeInput` (Stacks 08GE) of `Spaces/BoxGeneration/Inputs.lean` is
  proved by AxiomMath's `isIso_smallEtaleDerivedModuleBaseChangeMap` (`etaleBaseChange`).
* `lemma_5_4_unconditional`: **the paper's statement** (`Spaces.BoxGeneration.Lemma54Statement`),
  proved.  `lemma_5_4_of_factorization_unconditional`, `lemma_5_4_of_isAffineHom_unconditional`:
  the forms of `Spaces/BoxGeneration/Lemma54.lean` with their inputs proved.
* Non-vacuity: `exists_isCompactGeneratorQc_unconditional` (every qcqs space has a compact
  generator of `D_qc`).

## Proof of `lemma_5_4_unconditional`

`Spaces.BoxGeneration.lemma_5_4_of_factorization` proves the lemma from an étale surjection
`s : U ⟶ Y₁` from a qcqs `U` with `s ≫ f₁ = j ≫ p`, `j` a quasi-compact open immersion and `p`
affine.  GL26 takes `U` affine and uses Lemma 2.17 (`lem:quasi_affine_diagonal`: `U ⟶ T` is
quasi-affine) and Lemma 3.2.  Here `U` is chosen so that `s ≫ f₁` is quasi-affine directly:

1. `T` is quasi-compact, so there is an étale surjection `v : V ⟶ T` from an affine `V`
   (AxiomMath's `isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover`).  `v` is
   separated (étale out of an affine, `isSeparated_of_isEtale_of_isAffine`), locally
   quasi-finite (étale) and quasi-compact (Stacks 073B), hence quasi-affine by Zariski's main
   theorem (Stacks 082J, `isQuasiAffineHom_of_isQuasiFinite_isSeparated`).
2. `W = Y₁ ×_T V ⟶ Y₁` is étale, surjective and quasi-compact (base change of `v`), so `W` is
   quasi-compact; take an étale surjection `u : U ⟶ W` from an affine `U`, and `s = u ≫ pr₁`.
3. `s ≫ f₁ = (u ≫ pr₂) ≫ v`; `u ≫ pr₂ : U ⟶ V` is a morphism of affine spaces, hence affine and
   quasi-affine, so `s ≫ f₁` is quasi-affine (Stacks 03WN).
4. `s ≫ f₁` is quasi-compact and quasi-separated (Stacks 073B), so it factors as
   `U ⟶ \underline{Spec}_T((s ≫ f₁)_* 𝒪_U) ⟶ T` (Stacks 081X), the first map a quasi-compact open
   immersion (Stacks 086S, 03KS), the second affine; apply `lemma_5_4_of_factorization`.

This replaces GL26's Lemma 2.17 by step 1 (a weaker statement, for the étale `v` only, which is
all the proof needs).  The statement proved is `Lemma54Statement`, the paper's.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.BoxGeneration

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 08GE** (étale base change for `Rf_*`), proved. -/
theorem etaleBaseChange : BoxGeneration.EtaleBaseChangeInput B S hS := fun sq hg K =>
  AlgebraicGeometry.Space.isIso_smallEtaleDerivedModuleBaseChangeMap _ _ _ _ sq hg K

variable {B S hS}

/-- **Lemma 5.4** (`lem:neeman2023cor5_10`) when `f₁` is affine, unconditional
(`Spaces.BoxGeneration.lemma_5_4_of_isAffineHom` with its inputs proved). -/
theorem lemma_5_4_of_isAffineHom_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    {T Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ T) (f₂ : Y₂ ⟶ T)
    (hf₁ : IsAffineHom B S hS f₁.hom) (hTqs : IsAbsolutelyQuasiSeparated B S hS hZ T.1)
    (hY₁qc : IsQuasiCompactSpace B S hS Y₁.1) (hY₁qs : IsAbsolutelyQuasiSeparated B S hS hZ Y₁.1)
    (hY₂qc : IsQuasiCompactSpace B S hS Y₂.1) (hY₂qs : IsAbsolutelyQuasiSeparated B S hS hZ Y₂.1)
    (P₁ : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y₁.1 Y₁.2)
    (P₂ : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y₂.1 Y₂.2)
    (hP₁ : IsCompactGeneratorQc P₁) (hP₂ : IsCompactGeneratorQc P₂) :
    ∃ hG : Spaces.Dqc (pullback f₁ f₂) (boxObj f₁ f₂ (qcObj P₁) (qcObj P₂)),
      IsCompactGeneratorQc
        (⟨_, hG⟩ : Space.QuasicoherentDerivedCategory.{u, u} B S hS (pullback f₁ f₂).1
          (pullback f₁ f₂).2) :=
  BoxGeneration.lemma_5_4_of_isAffineHom hZ (tag08F4 B S hS) (tag08FA B S hS) (tag0A8A B S hS)
    (tag08I3Perfect B S hS) (perfectPullback B S hS) (etaleBaseChange B S hS)
    (flatPullbackExact B S hS) (flatPullbackSupport B S hS) (supportEmpty B S hS)
    (tag073B B S hS) (tag073BTwo B S hS) (quasiCompactSource B S hS) (tag09M8 B S hS)
    (tag09JB B S hS) (perfectQcoh B S hS) (affinePushforwardConservative B S hS) f₁ f₂ hf₁ hTqs
    hY₁qc hY₁qs hY₂qc hY₂qs P₁ P₂ hP₁ hP₂

/-- **Lemma 5.4** (`lem:neeman2023cor5_10`) for an étale surjection `s : U ⟶ Y₁` with
`s ≫ f₁ = j ≫ p` (`j` a quasi-compact open immersion, `p` affine), unconditional
(`Spaces.BoxGeneration.lemma_5_4_of_factorization` with its inputs proved). -/
theorem lemma_5_4_of_factorization_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    {T Y₁ Y₂ U P : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ T) (f₂ : Y₂ ⟶ T)
    (hTqs : IsAbsolutelyQuasiSeparated B S hS hZ T.1)
    (hY₁qc : IsQuasiCompactSpace B S hS Y₁.1) (hY₁qs : IsAbsolutelyQuasiSeparated B S hS hZ Y₁.1)
    (hY₂qc : IsQuasiCompactSpace B S hS Y₂.1) (hY₂qs : IsAbsolutelyQuasiSeparated B S hS hZ Y₂.1)
    (P₁ : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y₁.1 Y₁.2)
    (P₂ : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y₂.1 Y₂.2)
    (hP₁ : IsCompactGeneratorQc P₁) (hP₂ : IsCompactGeneratorQc P₂)
    (s : U ⟶ Y₁) (hs : IsEtale B S hS s.hom) (hsurj : IsSurjective B S hS s.hom)
    (hUqc : IsQuasiCompactSpace B S hS U.1) (hUqs : IsAbsolutelyQuasiSeparated B S hS hZ U.1)
    (j : U ⟶ P) (p : P ⟶ T) (hj : IsOpenImmersion B S hS j.hom)
    (hjqc : IsQuasiCompact B S hS j.hom) (hp : IsAffineHom B S hS p.hom)
    (hfac : s ≫ f₁ = j ≫ p) :
    ∃ hG : Spaces.Dqc (pullback f₁ f₂) (boxObj f₁ f₂ (qcObj P₁) (qcObj P₂)),
      IsCompactGeneratorQc
        (⟨_, hG⟩ : Space.QuasicoherentDerivedCategory.{u, u} B S hS (pullback f₁ f₂).1
          (pullback f₁ f₂).2) :=
  BoxGeneration.lemma_5_4_of_factorization hZ (tag08F4 B S hS) (tag08FA B S hS)
    (tag0A8A B S hS) (tag08I3Perfect B S hS) (perfectPullback B S hS) (etaleBaseChange B S hS)
    (flatPullbackExact B S hS) (flatPullbackSupport B S hS) (supportEmpty B S hS)
    (tag073B B S hS) (tag073BTwo B S hS) (quasiCompactSource B S hS) (tag09M8 B S hS)
    (tag09JB B S hS) (perfectQcoh B S hS) (affinePushforwardConservative B S hS)
    (openImmersionCounit B S hS) f₁ f₂ hTqs hY₁qc hY₁qs hY₂qc hY₂qs P₁ P₂ hP₁ hP₂ s hs hsurj hUqc
    hUqs j p hj hjqc hp hfac

/-- **Lemma 5.4** (`lem:neeman2023cor5_10`), the statement of the paper, unconditional: for
morphisms `f_i : Y_i ⟶ T` of quasi-compact quasi-separated algebraic spaces and compact
generators `P_i` of `D_qc(Y_i)`, `Lg₁^*P₁ ⊗^L Lg₂^*P₂` lies in `D_qc(Y₁ ×_T Y₂)` and is a compact
generator of it (`Spaces.BoxGeneration.Lemma54Statement`).  Proof: module docstring. -/
theorem lemma_5_4_unconditional (hZ : B.Contains (⊤_ Scheme.{u})) :
    BoxGeneration.Lemma54Statement (B := B) (S := S) (hS := hS) hZ := by
  intro T Y₁ Y₂ f₁ f₂ hTqc hTqs hY₁qc hY₁qs hY₂qc hY₂qs P₁ P₂ hP₁ hP₂
  -- Step 1: an affine étale surjection `v : V ⟶ T`; it is quasi-affine (082J).
  obtain ⟨V, v₀, hVaff, hvs, hvet⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS T.1 T.2).1 hTqc
  let v : Supported.representedSpace V ⟶ T := ObjectProperty.homMk v₀
  have hVqs : IsAbsolutelyQuasiSeparated B S hS hZ (Supported.representedSpace V).1 :=
    (Supported.nonVacuity_affine_univ (affineQuasiSeparatedYoneda B S hS) hZ V hVaff).2.1
  have hVqc : IsQuasiCompactSpace B S hS (Supported.representedSpace V).1 :=
    (Supported.nonVacuity_affine_univ (affineQuasiSeparatedYoneda B S hS) hZ V hVaff).1
  have hvsurj : IsSurjective B S hS v.hom :=
    (surjective_iff_surjective_pointsMap B S hS T.1 T.2 V v₀).1 hvs
  have hvqc : IsQuasiCompact B S hS v.hom := tag073B B S hS hZ T.2 hTqs hVqc v.hom
  have hvqa : Space.IsQuasiAffineHom B S hS v.hom :=
    isQuasiAffineHom_of_isQuasiFinite_isSeparated (Supported.representedSpace V).2 T.2
      ⟨isLocallyQuasiFinite_of_isEtale B S hS T.2 hvet, hvqc⟩
      (isSeparated_of_isEtale_of_isAffine B S hS T.2 V hVaff v₀ hvet)
  -- Step 2: `W = Y₁ ×_T V` is quasi-compact; an affine étale surjection `u : U ⟶ W`.
  have sqW : IsPullback (pullback.snd f₁ v) (pullback.fst f₁ v) v f₁ :=
    (IsPullback.of_hasPullback f₁ v).flip
  have hWqc : IsQuasiCompactSpace B S hS (pullback f₁ v).1 :=
    quasiCompactSource B S hS Y₁.2 hY₁qc (pullback.fst f₁ v).hom
      (isQuasiCompact_of_isPullback B S hS (AlgebraicSpaces.isPullback_hom B S hS sqW) hvqc)
  obtain ⟨U, u₀, hUaff, hus, huet⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS (pullback f₁ v).1
      (pullback f₁ v).2).1 hWqc
  let u : Supported.representedSpace U ⟶ pullback f₁ v := ObjectProperty.homMk u₀
  obtain ⟨hUqc, hUqs, -, -⟩ :=
    Supported.nonVacuity_affine_univ (affineQuasiSeparatedYoneda B S hS) hZ U hUaff
  let s : Supported.representedSpace U ⟶ Y₁ := u ≫ pullback.fst f₁ v
  have hs : IsEtale B S hS s.hom :=
    isEtale_comp B S hS huet
      (isEtale_of_isPullback B S hS (pullback.snd f₁ v) (pullback.fst f₁ v) v f₁ sqW hvet)
  have hssurj : IsSurjective B S hS s.hom :=
    isSurjective_comp B S hS
      ((surjective_iff_surjective_pointsMap B S hS (pullback f₁ v).1 (pullback f₁ v).2 U u₀).1 hus)
      (isSurjective_of_isPullback B S hS sqW hvsurj)
  -- Step 3: `s ≫ f₁ = (u ≫ pr₂) ≫ v` is quasi-affine.
  have hw : s ≫ f₁ = (u ≫ pullback.snd f₁ v) ≫ v := by
    simp only [s, Category.assoc, pullback.condition]
  have hUV : IsAffineHom B S hS (u ≫ pullback.snd f₁ v).hom :=
    isAffineHom_of_isAffineSpace_source_of_isAffineSpace_target B S hS hZ _
      (isAffineSpace_yoneda B S hS U hUaff) (isAffineSpace_yoneda B S hS V hVaff)
  have hqa : Space.IsQuasiAffineHom B S hS (s ≫ f₁).hom := by
    rw [hw]
    exact Spaces.Conservative.quasiAffineComp (Supported.representedSpace U).2 (Supported.representedSpace V).2
      T.2 (isQuasiAffineHom_of_isAffineHom hUV) hvqa
  -- Step 4: the factorization of Stacks 081X, 086S, 03KS.
  have hgqc : IsQuasiCompact B S hS (s ≫ f₁).hom := tag073B B S hS hZ T.2 hTqs hUqc _
  have hgqs : IsQuasiSeparated B S hS (s ≫ f₁).hom :=
    tag073BTwo B S hS hZ (Supported.representedSpace U).2 hUqs _
  let Pf := directImageSpec B S hS (s ≫ f₁) hgqc hgqs
  let j : Supported.representedSpace U ⟶ Pf.obj.left :=
    (toDirectImageSpec B S hS (s ≫ f₁) hgqc hgqs).left
  have hjw : j ≫ Pf.obj.hom = s ≫ f₁ := Over.w (toDirectImageSpec B S hS (s ≫ f₁) hgqc hgqs)
  have hp : IsAffineHom B S hS Pf.obj.hom.hom := Pf.property
  have hj : IsOpenImmersion B S hS j.hom :=
    (isQuasiAffineHom_iff_isOpenImmersion_toDirectImageSpec B S hS (s ≫ f₁) hgqc hgqs).1 hqa
  have hpqs : IsQuasiSeparated B S hS Pf.obj.hom.hom :=
    isQuasiSeparated_of_isSeparated B S hS
      (isSeparated_of_isAffineHom B S hS Pf.obj.hom.hom Pf.obj.left.2 T.2 hp)
  have hcomp : IsQuasiCompact B S hS (j.hom ≫ Pf.obj.hom.hom) := by
    change IsQuasiCompact B S hS (j ≫ Pf.obj.hom).hom
    rw [hjw]
    exact hgqc
  have hjqc : IsQuasiCompact B S hS j.hom :=
    isQuasiCompact_of_comp_of_isQuasiSeparated B S hS j.hom Pf.obj.hom.hom
      (Supported.representedSpace U).2 T.2 hcomp hpqs
  exact lemma_5_4_of_factorization_unconditional hZ f₁ f₂ hTqs hY₁qc hY₁qs hY₂qc hY₂qs P₁ P₂ hP₁
    hP₂ s hs hssurj hUqc hUqs j Pf.obj.hom hj hjqc hp hjw.symm

/-- **Non-vacuity of Lemma 5.4**, unconditional: every quasi-compact quasi-separated algebraic
space has a compact generator of `D_qc` (`Spaces.BoxGeneration.exists_isCompactGeneratorQc` with
06UQ, the support input, 0AEC, 0AED and 09M8 proved), so the hypotheses of
`lemma_5_4_unconditional` are met, for instance, by `f₁ = f₂ = 𝟙` of a qcqs space. -/
theorem exists_isCompactGeneratorQc_unconditional (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) :
    ∃ P : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2, IsCompactGeneratorQc P :=
  BoxGeneration.exists_isCompactGeneratorQc (tag06UQ B S hS) (supportTriangulated B S hS)
    (tag0AEC B S hS) (tag0AED B S hS) (tag09M8 B S hS) X hXqc hZ hXqs

end RelativeFM.SpacesVerified
