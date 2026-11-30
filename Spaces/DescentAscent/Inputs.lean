/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.LP26.Inputs

/-!
# Tagged AxiomMath inputs for GL26 §10 (descent and ascent)

AxiomMath theorems outside the import closure of `Spaces` that the files of
`Spaces/DescentAscent/` use, each stated verbatim (instantiated at the small étale ringed site of
an algebraic space) and discharged in `SpacesVerified`.

* `Tag08FVOneInput`: Stacks 08FV (1), AxiomMath's
  `AlgebraicGeometry.RingedSite.isPseudoCoherentFrom_of_distinguished_one_general`
  (`CategoryTheory/Sites/Cohomology/PseudoCoherent/DistinguishedTriangles.lean`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.DescentAscent

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance] HasDerivedCategory.standard smallEtaleRingedSite_hasSheafify
  smallEtaleRingedSite_wEqualsLocallyBijective

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 08FV, part (1)**: in a distinguished triangle `K ⟶ L ⟶ M ⟶ K[1]` of `D(𝒪_X)`, if
`K` is `(m + 1)`-pseudo-coherent and `L` is `m`-pseudo-coherent, then `M` is `m`-pseudo-coherent.
AxiomMath: `AlgebraicGeometry.RingedSite.isPseudoCoherentFrom_of_distinguished_one_general X m T hT
hK hL`
(`StacksFrontier/CategoryTheory/Sites/Cohomology/PseudoCoherent/DistinguishedTriangles.lean`),
verbatim, instantiated at `X := smallEtaleRingedSite B S hS X.1 X.2`. -/
def Tag08FVOneInput : Prop :=
  ∀ (X : AlgebraicSpaces B S hS) (m : ℤ)
    (T : Pretriangulated.Triangle (DerivedCategory (Modules.{u, u} B S hS X.1 X.2)))
    (_hT : T ∈ Pretriangulated.distinguishedTriangles)
    (_hK : (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherentFrom T.obj₁ (m + 1))
    (_hL : (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherentFrom T.obj₂ m),
    (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherentFrom T.obj₃ m

end RelativeFM.Spaces.DescentAscent
