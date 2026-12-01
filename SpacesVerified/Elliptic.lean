/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import SpacesVerified.Mates
import SpacesVerified.Statements
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackUnitComp

/-!
# GL26 Proposition 11.4, unconditional

The input of `Spaces/Elliptic/Inputs.lean`, proved from AxiomMath:

* `pullUnitComp : Elliptic.PullUnitCompInput` (Stacks 0D6D at the structure sheaf: the
  identifications `L(-)^*(𝒪[0]) ≅ 𝒪[0]` are compatible with composition): AxiomMath's
  `smallEtaleDerivedModulePullbackCompIso_hom_app_unit_comp`;

and **Proposition 11.4** (`prop:derived_pullback_ideal_sheaf`) with every input proved:
`proposition_11_4_unconditional` (as stated: `L(t')^*𝓘_{Δ_f} ≅ 𝓘_{Δ_{f'}}` for `f` proper flat,
`t` affine, the spaces Noetherian) and `proposition_11_4_cone_unconditional` (the cone `C_f`, for
`f` proper and flat).  Statements are those of `Spaces/Elliptic/Proposition114.lean`.
Non-vacuity: `f = t = 𝟙` of the base space over an affine locally Noetherian `S`
(`setup_hypotheses_satisfiable_unconditional`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Elliptic

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 0D6D at `𝒪`**, proved: AxiomMath's
`smallEtaleDerivedModulePullbackCompIso_hom_app_unit_comp`. -/
theorem pullUnitComp : Elliptic.PullUnitCompInput B S hS := fun f g =>
  smallEtaleDerivedModulePullbackCompIso_hom_app_unit_comp f g

variable {B S hS} {X Y T : AlgebraicSpaces B S hS} (f : Y ⟶ X) (t : T ⟶ X)

/-- **Proposition 11.4 for the cone `C_f`**, unconditional: for `f` proper and flat,
`L(t')^*C_f ≅ C_{f'}` (`Elliptic.proposition_11_4_cone_of` with every input proved). -/
theorem proposition_11_4_cone_unconditional (hf : IsProperHom f) (hfl : IsFlatHom f) :
    Nonempty (baseChangeKernel f f t (diagCone f) ≅ diagCone (pullback.snd f t)) :=
  Elliptic.proposition_11_4_cone_of f t (tag08IR B S hS) (pullUnitComp B S hS)
    (torIndependentSymm B S hS) (isFlatId B S hS) hf hfl

/-- **Proposition 11.4** (`prop:derived_pullback_ideal_sheaf`), unconditional.  Let `X` be a
Noetherian algebraic space, `t : T ⟶ X` an affine morphism from a Noetherian algebraic space and
`f : Y ⟶ X` a proper flat morphism from a Noetherian algebraic space.  Then
`L(t')^*𝓘_{Δ_f} ≅ 𝓘_{Δ_{f'}}` (`Elliptic.proposition_11_4` with every input proved). -/
theorem proposition_11_4_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    (hX : IsNoetherianSpace hZ X) (hT : IsNoetherianSpace hZ T)
    (ht : IsAffineHom B S hS t.hom) (hY : IsNoetherianSpace hZ Y) (hf : IsProperHom f)
    (hfl : IsFlatHom f) :
    Nonempty (baseChangeKernel f f t (diagIdeal f) ≅ diagIdeal (pullback.snd f t)) :=
  Elliptic.proposition_11_4 f t (tag08IR B S hS) (pullUnitComp B S hS)
    (torIndependentSymm B S hS) (isFlatId B S hS) hZ hX hT ht hY hf hfl

end RelativeFM.SpacesVerified
