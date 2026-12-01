/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackTensorComp

/-!
# Stacks 07A4 is compatible with the composition isomorphisms of 0D6D (`PullTensorCompInput`)

The tagged input `Spaces.Mates.PullTensorCompInput` (`Spaces/Mates/Inputs.lean`), used by the
monoidality of the composition isomorphisms `d_{f,g}` (`Spaces/BaseChangeAdjoints/
MonoidalBaseChange.lean`) and hence by GL26 Lemma 9.2 (`lem:base_change_relative_dualizing_complex`,
`Spaces/BaseChangeAdjoints/Lemma92.lean`), is AxiomMath's
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_comp`
(`StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedPullbackTensorComp.lean`): the
statement is that theorem verbatim, with `smallEtaleDerivedModulePullbackCompIso B S hS f g` written
out by its body `BaseChange.moduleCompIso f g`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 07A4 with 0D6D**, proved: the isomorphism `Lg^*(A ⊗^L A') ≅ Lg^*A ⊗^L Lg^*A'` is
compatible with the composition isomorphisms `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` (AxiomMath's
`smallEtaleDerivedPullbackTensorIso_comp`). -/
theorem pullTensorComp : Spaces.Mates.PullTensorCompInput B S hS := fun f g =>
  smallEtaleDerivedPullbackTensorIso_comp f g

end RelativeFM.SpacesVerified

#print axioms RelativeFM.SpacesVerified.pullTensorComp
