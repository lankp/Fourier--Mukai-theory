/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import SpacesVerified.Mates
import SpacesVerified.Statements
import SpacesVerified.RelPerfect
import SpacesVerified.Conservative
import Spaces.Elliptic.IdealSheafResults
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackUnitComp

/-!
# GL26 Lemma 11.1 and Proposition 11.4, unconditional

The input of `Spaces/Elliptic/Inputs.lean`, proved from AxiomMath:

* `pullUnitComp : Elliptic.PullUnitCompInput` (Stacks 0D6D at the structure sheaf: the
  identifications `L(-)^*(𝒪[0]) ≅ 𝒪[0]` are compatible with composition): AxiomMath's
  `smallEtaleDerivedModulePullbackCompIso_hom_app_unit_comp`;

**Lemma 11.1** (`lem:ideal_sheaf_relatively_perfect`) with every input proved:
`isRelativelyPerfect_fst_snd_diagCone` (`C_f` is relatively perfect over both factors for `f`
proper and flat; statement of `Spaces/Elliptic/Lemma111.lean` `lemma_11_1_of`); and
**Proposition 11.4** (`prop:derived_pullback_ideal_sheaf`) with every input proved:
`nonempty_baseChangeKernel_idealSheaf_iso` (`L(t')^*𝓘_{Δ_f} ≅ 𝓘_{Δ_{f'}}` for `f` proper and flat
and the ideal sheaf `𝓘_{Δ_f}` of the diagonal; statement of
`Spaces/Elliptic/IdealSheafResults.lean` `proposition_11_4_idealSheaf`) and
`proposition_11_4_cone_unconditional` (the same for the cone `C_f`).

The manuscript's statements are `isRelativelyPerfect_fst_snd_diagCone_of_qcqs` (Lemma 11.1) and
`nonempty_baseChangeKernel_idealSheaf_iso_of_isAffineHom` (Proposition 11.4); the general forms
(any `Y`, any `t`) are `isRelativelyPerfect_fst_snd_diagCone` and
`nonempty_baseChangeKernel_idealSheaf_iso`.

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

/-- **`C_f` is relatively perfect over both factors** (the general form of Lemma 11.1, for any `Y`),
unconditional: for `f : Y ⟶ X` proper and flat, `C_f = cone(𝒪_{Y ×_X Y} ⟶ R(Δ_f)_*𝒪_Y)` is
relatively perfect for both projections `p, q : Y ×_X Y ⟶ Y` (`Elliptic.lemma_11_1_of` with Stacks
06UQ, 08F4, 08FA, 08IN, 08F7/073H and the exactness of flat pullback proved). -/
theorem isRelativelyPerfect_fst_snd_diagCone (hf : IsProperHom f) (hfl : IsFlatHom f) :
    IsRelativelyPerfect (pullback.fst f f) (diagCone f) ∧
      IsRelativelyPerfect (pullback.snd f f) (diagCone f) :=
  Elliptic.lemma_11_1_of f (tag06UQ B S hS) (tag08F4 B S hS) (tag08FA B S hS) (tag08IN B S hS)
    (flatPullbackExact B S hS) (affinePushIsLE B S hS) hf hfl

/-- **Lemma 11.1** (`lem:ideal_sheaf_relatively_perfect`), unconditional.  Let `f : Y ⟶ X` be a
proper flat morphism of algebraic spaces with `Y` quasi-compact and quasi-separated, and `C_f` the
cone of the unit `𝒪_{Y ×_X Y} ⟶ R(Δ_f)_*𝒪_Y`.  Then `C_f` is relatively perfect for both
projections `p, q : Y ×_X Y ⟶ Y`.  The case of `isRelativelyPerfect_fst_snd_diagCone`. -/
theorem isRelativelyPerfect_fst_snd_diagCone_of_qcqs (hZ : B.Contains (⊤_ Scheme.{u}))
    (_hYqc : IsQuasiCompactSpace B S hS Y.1) (_hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (hf : IsProperHom f) (hfl : IsFlatHom f) :
    IsRelativelyPerfect (pullback.fst f f) (diagCone f) ∧
      IsRelativelyPerfect (pullback.snd f f) (diagCone f) :=
  isRelativelyPerfect_fst_snd_diagCone f hf hfl

/-- **Proposition 11.4 for the cone `C_f`**, unconditional: for `f` proper and flat,
`L(t')^*C_f ≅ C_{f'}` (`Elliptic.proposition_11_4_cone_of` with every input proved). -/
theorem proposition_11_4_cone_unconditional (hf : IsProperHom f) (hfl : IsFlatHom f) :
    Nonempty (baseChangeKernel f f t (diagCone f) ≅ diagCone (pullback.snd f t)) :=
  Elliptic.proposition_11_4_cone_of f t (tag08IR B S hS) (pullUnitComp B S hS)
    (torIndependentSymm B S hS) (isFlatId B S hS) hf hfl

/-- **The derived pullback of the ideal sheaf of the diagonal** (the general form of Proposition
11.4, for any `t`), unconditional: for `t : T ⟶ X` and `f : Y ⟶ X` proper and flat,
`L(t')^*𝓘_{Δ_f} ≅ 𝓘_{Δ_{f'}}`, with `𝓘_{Δ_f}` the ideal sheaf of the diagonal in degree zero,
`f' : Y ×_X T ⟶ T` and `t' : Y ×_X Y ×_X T ⟶ Y ×_X Y` (`Elliptic.proposition_11_4_idealSheaf`
with every input proved). -/
theorem nonempty_baseChangeKernel_idealSheaf_iso (hf : IsProperHom f) (hfl : IsFlatHom f) :
    Nonempty (baseChangeKernel f f t (idealSheaf f) ≅ idealSheaf (pullback.snd f t)) :=
  Elliptic.proposition_11_4_idealSheaf (tag08IR B S hS) (pullUnitComp B S hS)
    (torIndependentSymm B S hS) (isFlatId B S hS) f t hf hfl

/-- **Proposition 11.4** (`prop:derived_pullback_ideal_sheaf`), unconditional.  Let `X` be an
algebraic space, `t : T ⟶ X` an affine morphism and `f : Y ⟶ X` a proper flat morphism of
algebraic spaces, and let `𝓘_{Δ_f}` (resp. `𝓘_{Δ_{f'}}`) be the ideal sheaf of the diagonal
`Δ_f : Y ⟶ Y ×_X Y` (resp. `Δ_{f'} : Y ×_X T ⟶ Y ×_X Y ×_X T`), in degree zero.  Then
`L(t')^*𝓘_{Δ_f} ≅ 𝓘_{Δ_{f'}}`.  The case of `nonempty_baseChangeKernel_idealSheaf_iso`.

Deviation (proof): Tor independent base change (Stacks 0CTQ, 08IR), not GL26's argument through
the affineness of `t` (Stacks 07U8, `t'` affine). -/
theorem nonempty_baseChangeKernel_idealSheaf_iso_of_isAffineHom
    (_ht : IsAffineHom B S hS t.hom) (hf : IsProperHom f) (hfl : IsFlatHom f) :
    Nonempty (baseChangeKernel f f t (idealSheaf f) ≅ idealSheaf (pullback.snd f t)) :=
  nonempty_baseChangeKernel_idealSheaf_iso f t hf hfl

end RelativeFM.SpacesVerified
