/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces
import SpacesVerified.BaseChange
import SpacesVerified.Discharge

/-!
# Kernels over algebraic spaces, unconditional: GL26 Lemmas 2.25 and 2.26

Guisado Villalgordo–Lank (GL26), §2.5.  `Spaces/Kernels/` adds no tagged input; its results use
Stacks 08F4, 08F5, 08IN, 0D6D and 0A1K/08IR (`Spaces/AxiomMathInputs.lean`,
`Spaces/BaseChange/Inputs.lean`), all proved in `SpacesVerified/Discharge.lean` and
`SpacesVerified/BaseChange.lean`.  With them:

* **Lemma 2.25** (`lem:funct_on_kernel`), as stated: `nonempty_transformOver_diagKernel_iso`
  (`Spaces.Kernels.lemma_2_25_of_isProper`); its special case for `f` also flat between
  Noetherian spaces: `lemma_2_25_unconditional`;
* **Lemma 2.26** (`lem:convolution`), as stated: `nonempty_transformOver_comp_iso_convolution`
  (`Spaces.Kernels.lemma_2_26_of`); its special case for all `f_i` proper and flat between
  Noetherian spaces: `lemma_2_26_unconditional`.

`Spaces/InternalHom/TensorHomNatural.lean` (wave 11, Lemma 2.10's naturality in `M` and `K`,
`lemma_2_10_naturality_M`, `lemma_2_10_naturality_K`) uses no tagged input, so it is already
unconditional in `Spaces`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 2.25** (`lem:funct_on_kernel`), unconditional: for `f : Y ⟶ S'` a proper flat
morphism of Noetherian algebraic spaces, the integral transform with kernel `Δ_* 𝒪_Y` is the
identity on `D_qc(Y)` (`Spaces.Kernels.lemma_2_25` with 08F4 and 08IN proved).  A special case
of `nonempty_transformOver_diagKernel_iso`, which is GL26's statement (`f` proper). -/
theorem lemma_2_25_unconditional {S' Y : AlgebraicSpaces B S hS} (f : Y ⟶ S')
    (hZ : B.Contains (⊤_ Scheme.{u})) (hS' : IsNoetherianSpace hZ S')
    (hY : IsNoetherianSpace hZ Y) (hf : IsProperHom f) (hfl : IsFlatHom f) :
    Nonempty ((Spaces.Dqc Y).ι ⋙ transformOver f f (Kernels.diagKernel f) ≅ (Spaces.Dqc Y).ι) :=
  Kernels.lemma_2_25 f (tag08F4 B S hS) (tag08IN B S hS) hZ hS' hY hf hfl

/-- **Lemma 2.25** (`lem:funct_on_kernel`), unconditional, as stated: for a proper morphism
`f : Y ⟶ S'` of algebraic spaces with diagonal `Δ : Y ⟶ Y ×_{S'} Y`, `Φ_{RΔ_*𝒪_Y} ≅ id` on
`D_qc(Y)` (`Spaces.Kernels.lemma_2_25_of_isProper` with 08F4 and 08IN proved). -/
theorem nonempty_transformOver_diagKernel_iso {S' Y : AlgebraicSpaces B S hS} (f : Y ⟶ S')
    (hf : IsProperHom f) :
    Nonempty ((Spaces.Dqc Y).ι ⋙ transformOver f f (Kernels.diagKernel f) ≅ (Spaces.Dqc Y).ι) :=
  Kernels.lemma_2_25_of_isProper f (tag08F4 B S hS) (tag08IN B S hS) hf

/-- **Lemma 2.26** (`lem:convolution`), unconditional, as stated: for morphisms
`f_i : Y_i ⟶ S'` of algebraic spaces with `f₁` proper and flat and `f₂` proper,
`K₁ ∈ D_qc(Y₁ ×_{S'} Y₂)` and `K₂ ∈ D_qc(Y₂ ×_{S'} Y₃)`, `Φ_{K₂} ∘ Φ_{K₁} ≅ Φ_{K₂ ⋆ K₁}` on
`D_qc(Y₁)` (`Spaces.Kernels.lemma_2_26_of` with 0A1K/08IR, 0D6D, 08IN, 08F4 and 08F5 proved). -/
theorem nonempty_transformOver_comp_iso_convolution {S' Y₁ Y₂ Y₃ : AlgebraicSpaces B S hS}
    {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'} {f₃ : Y₃ ⟶ S'} {K₁ : D B S hS (pullback f₁ f₂)}
    {K₂ : D B S hS (pullback f₂ f₃)} (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hK₁ : Spaces.Dqc _ K₁) (hK₂ : Spaces.Dqc _ K₂) :
    Nonempty ((Spaces.Dqc Y₁).ι ⋙ transformOver f₁ f₂ K₁ ⋙ transformOver f₂ f₃ K₂ ≅
      (Spaces.Dqc Y₁).ι ⋙ transformOver f₁ f₃ (Kernels.convolution f₁ f₂ f₃ K₁ K₂)) :=
  Kernels.lemma_2_26_of (flatBaseChange B S hS) (compIsoAgree B S hS) (tag08IN B S hS)
    (tag08F4 B S hS) (tag08F5 B S hS) hf₁ hfl₁ hf₂ hK₁ hK₂

/-- **Lemma 2.26** (`lem:convolution`), unconditional: for `f_i : Y_i ⟶ S'` proper flat
morphisms of Noetherian algebraic spaces, `K₁ ∈ D_qc(Y₁ ×_{S'} Y₂)`, `K₂ ∈ D_qc(Y₂ ×_{S'} Y₃)`,
`Φ_{K₂} ∘ Φ_{K₁} ≅ Φ_{K₂ ⋆ K₁}` on `D_qc(Y₁)` (`Spaces.Kernels.lemma_2_26` with 0A1K/08IR, 0D6D,
08IN, 08F4 and 08F5 proved).  A special case of
`nonempty_transformOver_comp_iso_convolution`, which is GL26's statement (`f₁` proper and flat,
`f₂` proper). -/
theorem lemma_2_26_unconditional {S' Y₁ Y₂ Y₃ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'}
    {f₂ : Y₂ ⟶ S'} {f₃ : Y₃ ⟶ S'} {K₁ : D B S hS (pullback f₁ f₂)}
    {K₂ : D B S hS (pullback f₂ f₃)} (hZ : B.Contains (⊤_ Scheme.{u}))
    (hS' : IsNoetherianSpace hZ S') (hY₁ : IsNoetherianSpace hZ Y₁)
    (hY₂ : IsNoetherianSpace hZ Y₂) (hY₃ : IsNoetherianSpace hZ Y₃)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (hf₃ : IsProperHom f₃) (hfl₃ : IsFlatHom f₃) (hK₁ : Spaces.Dqc _ K₁)
    (hK₂ : Spaces.Dqc _ K₂) :
    Nonempty ((Spaces.Dqc Y₁).ι ⋙ transformOver f₁ f₂ K₁ ⋙ transformOver f₂ f₃ K₂ ≅
      (Spaces.Dqc Y₁).ι ⋙ transformOver f₁ f₃ (Kernels.convolution f₁ f₂ f₃ K₁ K₂)) :=
  Kernels.lemma_2_26 (flatBaseChange B S hS) (compIsoAgree B S hS) (tag08IN B S hS)
    (tag08F4 B S hS) (tag08F5 B S hS) hZ hS' hY₁ hY₂ hY₃ hf₁ hfl₁ hf₂ hfl₂ hf₃ hfl₃ hK₁ hK₂

end RelativeFM.SpacesVerified
