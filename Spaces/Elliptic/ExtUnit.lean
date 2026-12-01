/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.Kernels.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.ModuleHigherPushforwardEtaleBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.ModulePushforwardGlobalSections
import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleCohomologyComparisonDef
import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.GlobalSectionsCorepresentable

/-!
# Maps out of the structure sheaf compute cohomology

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11, proof
of Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`): the fibre statement uses
`Hom^•(𝒪_C, 𝒪_C) = H^•(C, 𝒪_C)` for the fibre `C` (`k ⊕ k[-1]` for a curve of genus one).  This
file proves the identification for any algebraic space `X` and any `𝒪_X`-module `F` (no Stacks
tag; standard: `Ext^n(𝒪_X, F) = Hⁿ(X, F)`, the unit corepresents global sections):
`Hom_{D(𝒪_X)}(𝒪_X, F[n]) ≃ Hⁿ(X, F)`, `homStructureObjAddEquiv`, where `Hⁿ(X, F)` is the `n`-th
right derived functor of global sections on the small étale site, read in abelian groups
(AxiomMath's `Space.globalSectionsAb`; injective resolutions:
`Space.hasInjectiveResolutions_modules`).

## Proof

`Hom_{D(𝒪_X)}(𝒪_X, F[n]) ≃ Ext^n(𝒪_X, F)` (Mathlib's `Abelian.Ext.homAddEquiv`), and
`Ext^n(𝒪_X, -) ≅ Rⁿ Γ` because `𝒪_X` corepresents `Γ` (AxiomMath's
`ModuleSheafCohomology.extFunctorObjIsoRightDerived` with
`SiteModules.coyonedaUnitGlobalSectionsIso`; global sections are left exact,
`SiteModules.preservesFiniteLimits_globalSectionsFunctor_ringUniverse`).  All AxiomMath results
used are in the `Spaces` import closure.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Elliptic

open RelativeFM.Spaces RelativeFM.Spaces.Kernels

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 6000] hasInjectiveResolutions_modules

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (X : AlgebraicSpaces B S hS)

/-- Global sections, read in abelian groups, are left exact. -/
instance preservesFiniteLimits_globalSectionsAb :
    PreservesFiniteLimits (globalSectionsAb B S hS X) := by
  have := Stacks.Cohomology.SiteModules.preservesFiniteLimits_globalSectionsFunctor_ringUniverse
    (Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)
  exact comp_preservesFiniteLimits _ _

/-- **`Hom(𝒪_X, F[n]) = Hⁿ(X, F)`**: maps in `D(𝒪_X)` from the structure sheaf to the `n`-th shift
of an `𝒪_X`-module `F` (in degree zero) are the `n`-th cohomology of `F` on the small étale site,
as abelian groups. -/
def homStructureObjAddEquiv (F : Space.Modules.{u, u} B S hS X.1 X.2) (n : ℕ) :
    (structureObj X ⟶ ((DerivedCategory.singleFunctor _ 0).obj F)⟦(n : ℤ)⟧) ≃+
      (((globalSectionsAb B S hS X).rightDerived n).obj F) :=
  letI := hasExt_of_hasDerivedCategory.{u + 1} (Space.Modules.{u, u} B S hS X.1 X.2)
  (Abelian.Ext.homAddEquiv (X := SheafOfModules.unit _) (Y := F) (n := n)).symm.trans
    ((ModuleSheafCohomology.extFunctorObjIsoRightDerived (globalSectionsAb B S hS X)
      (SheafOfModules.unit _)
      (Stacks.Cohomology.SiteModules.coyonedaUnitGlobalSectionsIso _).symm n).app
        F).addCommGroupIsoToAddEquiv

end RelativeFM.Spaces.Elliptic
