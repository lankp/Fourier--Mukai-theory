/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.Statements.Notions
import Spaces.LP26.Inputs
import Spaces.PerfectLocality.Inputs
import Spaces.QuasiPerfect.Inputs
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentModules
import StacksFrontier.AlgebraicGeometry.Spaces.Properness.ProperSupport
import StacksFrontier.AlgebraicGeometry.Spaces.TorIndependence

/-!
# Tagged AxiomMath inputs of GL26 §6, second half (`D^b_coh` and integral transforms)

Guisado Villalgordo–Lank (GL26), §6 (`sec:properness`): the AxiomMath theorems outside the
`Spaces` import list that `Spaces/Dbcoh/` uses and that are not already tagged elsewhere in the
tree, each stated verbatim (conventions of `Spaces/AxiomMathInputs.lean`, CLAUDE.md rule 2,
`results/STACKS_POLICY.md`) and discharged in `SpacesVerified` by the declaration it names.

| input | Stacks | AxiomMath declaration | AxiomMath file |
|---|---|---|---|
| `TorIndependentOfIsFlatLeftInput` | 08IP (flat case) | `AlgebraicGeometry.Space.torIndependent_of_isFlat_left` | `Spaces/Perfect/ProperFlatSingleDegreeRankLocus.lean` |
| `ProperNoetherianInput` | 04ZK, 03ZM | `AlgebraicGeometry.Space.isNoetherian_of_isProper` | `Spaces/SurfaceTransfer/DominatingNormalizationReduction.lean` |
| `Tag08GKInput` | 08GK | `AlgebraicGeometry.Space.derivedCategoryBBounded_derivedModulePushforward` | `Spaces/Perfect/ProperSupportDerivedPushforwardCoherent.lean` |
| `ProperSupportOfIsProperInput` | 0CZD, 07TZ | `AlgebraicGeometry.Space.hasProperSupport_toSheaf_of_isProper` | `Spaces/Properness/ProperMorphismSupport.lean` |
| `CoherentFiniteTypeInput` | 03DL (8) | `AlgebraicGeometry.Space.isFiniteTypeOnSite_of_isCoherentOnSite` | `Spaces/CoherentStalkLocalProperties.lean` |
| `TensorIsLEInput` | 06YU (right `t`-exactness of `⊗^L`) | `Stacks.SheafOfModules.DerivedTensorProduct.isLE_tensor_general` | `CategoryTheory/Sites/Cohomology/DerivedTensor/RightTExactnessGeneral.lean` † |
| `PerfectTensorPseudoCoherentInput` | 09J9 (2), one factor perfect | `AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedTensor_of_isPerfect` | `Spaces/Perfect/SmallEtalePerfectTensorPseudoCoherent.lean` |

(paths relative to `StacksFrontier/AlgebraicGeometry/`, or to `StacksFrontier/` when marked †,
AxiomMath commit `f56a316`.)

The other inputs used by `Spaces/Dbcoh/` are already in the tree: `Tag06UQInput`, `Tag08F4Input`,
`Tag08F5Input` (`Spaces/AxiomMathInputs.lean`); `LP26.Tag08IKInput`, `LP26.Tag08HPInput`,
`LP26.Tag08FU2Input`, `LP26.Tag073BInput`, `LP26.Tag0AFJInput`, `LP26.Tag09M8Input`,
`LP26.PerfectQcohInput`, `LP26.PerfectPullbackInput`, `LP26.CoherentOfIsoInput`,
`LP26.OpenSubspaceQuasiCompactInput`, `LP26.PullbackDisjointInput`, `LP26.SupportEmptyInput`
(`Spaces/LP26/Inputs.lean`); `PerfectLocality.PseudoCoherentPullbackInput`
(`Spaces/PerfectLocality/Inputs.lean`); `Tag08I3PerfectInput` (`Spaces/InternalHom/Inputs.lean`);
`Perfectness.PerfectTensorGEInput`, `Perfectness.PerfectTensorLEInput`
(`Spaces/Perfectness/Inputs.lean`); `Supported.SupportTriangulatedInput`, `Supported.Tag0AECInput`,
`Supported.Tag0AEDInput` (`Spaces/Supported/`); and, for non-vacuity only, the inputs of
`Spaces/Statements/Inputs.lean`.

## Modules added to the import list

`StacksFrontier.AlgebraicGeometry.Spaces.TorIndependence` (the definition `TorIndependent`,
Stacks 08IP; 1 module beyond the closure) and
`StacksFrontier.AlgebraicGeometry.Spaces.Properness.ProperSupport` (the definitions
`IsProperOver`, `HasProperSupport`, Stacks 0CZD; 18 modules beyond the closure, none of them
`MilnorPatching.Relative`).  `StacksFrontier.AlgebraicGeometry.Spaces.CoherentModules` (the class
`IsCoherent`, Stacks 07UA) and `StacksFrontier.AlgebraicGeometry.Spaces.ProperBaseChange`
(`isProper_isStableUnderBaseChange`, Stacks 04WP, used in `Spaces/Dbcoh/Coherent.lean`) are
already in the closure.

## Spelling

* AxiomMath's abbreviation `derivedModulePushforward B S hS f`
  (`Spaces/QuasicoherentDerivedDirectImage.lean`, outside the import list) is written out by its
  body, as in `Spaces.Tag08FAInput`; it is also the body of `Spaces.push f`.
* `ProperSupportOfIsProperInput` and `CoherentFiniteTypeInput` are AxiomMath's statements at
  `Space.Modules.{u, u}` (AxiomMath's first one is stated for `Modules.{u, m}`).
* `TensorIsLEInput` is AxiomMath's theorem about an arbitrary ringed site `X` and an arbitrary
  derived tensor product `T` on it, **instantiated** at the small étale ringed site
  `smallEtaleRingedSite B S hS X.1 X.2` of an algebraic space and AxiomMath's
  `smallEtaleDerivedTensorProduct B S hS X`, whose `tensor` is `Spaces.tensor X` by definition
  (as `Spaces/Functors.lean` uses it).  The discharge is
  `fun X K L a b => isLE_tensor_general (smallEtaleDerivedTensorProduct B S hS X) K L a b`.
* `PerfectTensorPseudoCoherentInput`: AxiomMath's abbreviations `spaceDerivedCategory B S hS Z`,
  `spaceHasDerivedCategory B S hS Z` and `spaceIsPerfect B S hS Z E`
  (`Spaces/SpaceDerivedCategory.lean`, `Spaces/SpaceDerivedCategoryPerfect.lean`, outside the
  import list) are written out by their bodies: the derived category of
  `Space.Modules.{u, u} B S hS Z.1 Z.2` at `HasDerivedCategory.standard`, and
  `(smallEtaleRingedSite B S hS Z.1 Z.2).IsPerfect E`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Dbcoh

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **A flat morphism is Tor independent of every morphism into its target** (Stacks 08IP): if
`f : X ⟶ Y` is flat, then `X` and `Y'` are Tor independent over `Y` for every `g : Y' ⟶ Y`.
AxiomMath: `AlgebraicGeometry.Space.torIndependent_of_isFlat_left f g hf`
(`Spaces/Perfect/ProperFlatSingleDegreeRankLocus.lean`), verbatim. -/
def TorIndependentOfIsFlatLeftInput : Prop :=
  ∀ {X Y' Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y' ⟶ Y) (_hf : IsFlat B S hS f.hom),
    TorIndependent X.2 Y'.2 Y.2 f.hom g.hom

/-- **An algebraic space proper over a Noetherian algebraic space is Noetherian** (Stacks 04ZK
for local Noetherianity; quasi-compact and quasi-separated because the morphism is).  AxiomMath:
`AlgebraicGeometry.Space.isNoetherian_of_isProper hZ hX hY hYN f hf`
(`Spaces/SurfaceTransfer/DominatingNormalizationReduction.lean`), verbatim. -/
def ProperNoetherianInput : Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u}))
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (_hX : IsAlgebraicSpace B S hS X)
    (_hY : IsAlgebraicSpace B S hS Y) (_hYN : IsNoetherian B S hS hZ Y) (f : X ⟶ Y)
    (_hf : IsProper B S hS f), IsNoetherian B S hS hZ X

/-- **Stacks 08GK**: for `f : X ⟶ Y` locally of finite type with `Y` Noetherian and
`E ∈ D^b_Coh(𝒪_X)` such that the support of every `Hⁱ(E)` is proper over `Y`,
`Rf_*E ∈ D^b_Coh(𝒪_Y)`.  AxiomMath:
`AlgebraicGeometry.Space.derivedCategoryBBounded_derivedModulePushforward B S hS hZ f hf hY E hE
hsupp` (`Spaces/Perfect/ProperSupportDerivedPushforwardCoherent.lean`), verbatim, with
`derivedModulePushforward B S hS f` written out by its body (module docstring). -/
def Tag08GKInput : Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsLocallyOfFiniteType B S hS f.hom) (_hY : IsNoetherian B S hS hZ Y.1)
    (E : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2))
    (_hE : DerivedCategoryB.derivedCategoryBBounded (isCoherent.{u, u} B S hS X.1 X.2) E)
    (_hsupp : ∀ i : ℤ, HasProperSupport B S hS X.2 Y.2 f.hom hf
      ((SheafOfModules.toSheaf _).obj
        ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj E))),
    DerivedCategoryB.derivedCategoryBBounded (isCoherent.{u, u} B S hS Y.1 Y.2)
      ((Stacks.Cohomology.DerivedPushforward.derivedPushforward
        (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
        (smallEtaleRingedToposHom B S hS f)).obj E)

/-- **A finite type module on the source of a proper morphism has support proper over the
target** (Stacks 0CZD, with 07TZ for the closedness of the support).  AxiomMath:
`AlgebraicGeometry.Space.hasProperSupport_toSheaf_of_isProper B S hS hX hY f hf hproper F`
(`Spaces/Properness/ProperMorphismSupport.lean`), verbatim, at `Space.Modules.{u, u}`. -/
def ProperSupportOfIsProperInput : Prop :=
  ∀ {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsLocallyOfFiniteType B S hS f)
    (_hproper : IsProper B S hS f) (F : Space.Modules.{u, u} B S hS X hX)
    [SheafOfModules.IsFiniteTypeOnSite F],
    HasProperSupport B S hS hX hY f hf ((SheafOfModules.toSheaf _).obj F)

/-- **A module coherent on the small étale site is of finite type on that site** (Stacks
03DL (8)).  AxiomMath: `AlgebraicGeometry.Space.isFiniteTypeOnSite_of_isCoherentOnSite B S hS X M`
(`Spaces/CoherentStalkLocalProperties.lean`), verbatim. -/
def CoherentFiniteTypeInput : Prop :=
  ∀ (X : AlgebraicSpaces B S hS) (M : Space.Modules.{u, u} B S hS X.1 X.2)
    [SheafOfModules.IsCoherentOnSite M], SheafOfModules.IsFiniteTypeOnSite M

/-- **`⊗^L` is right `t`-exact in both variables** (Stacks 06YU): for `K ∈ D^{≤ a}` and
`L ∈ D^{≤ b}`, `K ⊗^L L ∈ D^{≤ a + b}`.  AxiomMath:
`Stacks.SheafOfModules.DerivedTensorProduct.isLE_tensor_general T K L a b`
(`StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/RightTExactnessGeneral.lean`),
instantiated at the small étale ringed site of an algebraic space `X` and
`T = smallEtaleDerivedTensorProduct B S hS X` (module docstring). -/
def TensorIsLEInput : Prop :=
  ∀ (X : AlgebraicSpaces B S hS)
    (K L : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (a b : ℤ) [K.IsLE a] [L.IsLE b],
    (((smallEtaleDerivedTensorProduct B S hS X).tensor.obj K).obj L).IsLE (a + b)

/-- **Stacks 09J9 (2), for a perfect factor, on an algebraic space**: if `E` is perfect and `K`
pseudo-coherent in `D(𝒪_Z)`, then `E ⊗^L K` is pseudo-coherent.  AxiomMath:
`AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedTensor_of_isPerfect E K hE hK`
(`Spaces/Perfect/SmallEtalePerfectTensorPseudoCoherent.lean`), verbatim, with
`spaceDerivedCategory`, `spaceHasDerivedCategory`, `spaceIsPerfect` written out (module
docstring). -/
def PerfectTensorPseudoCoherentInput : Prop :=
  ∀ {Z : AlgebraicSpaces B S hS} (E K : DerivedCategory (Space.Modules.{u, u} B S hS Z.1 Z.2))
    (_hE : (smallEtaleRingedSite B S hS Z.1 Z.2).IsPerfect E)
    (_hK : (smallEtaleRingedSite B S hS Z.1 Z.2).IsPseudoCoherent K),
    (smallEtaleRingedSite B S hS Z.1 Z.2).IsPseudoCoherent
      (((smallEtaleDerivedTensor B S hS Z).obj E).obj K)

end RelativeFM.Spaces.Dbcoh
