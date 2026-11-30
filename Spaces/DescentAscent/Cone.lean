/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.DescentAscent.Inputs
import Spaces.Elliptic.Lemma111

/-!
# Two out of three for `D^b_coh`

GL26's proofs of Proposition 10.11 (2) (`prop:descent`, case `prop:descent2_closed`) and of
Theorem 12.3 take cones of morphisms of `D^b_coh(X)` and use that they lie in `D^b_coh(X)`.

* `dbCoh_obj₃`: in a distinguished triangle of `D(𝒪_X)` whose first two vertices lie in
  `D^b_coh(X)`, so does the third.  Boundedness and quasi-coherence: `Elliptic.dbqc_obj₃` (Stacks
  06UQ and the `t`-structure); pseudo-coherence: Stacks 08FV (1) (`Tag08FVOneInput`) in every
  degree, with the degree-free criterion Stacks 08FU (2) (`LP26.Tag08FU2Input`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace RelativeFM.Spaces.DescentAscent

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Two out of three for `D^b_coh`**: in a distinguished triangle of `D(𝒪_X)`, if the first two
vertices lie in `D^b_coh(X)` then so does the third.  From `Elliptic.dbqc_obj₃` and Stacks 08FV (1)
in every degree (`h08FV1`), with Stacks 08FU (2) (`h08FU`). -/
theorem dbCoh_obj₃ (h06 : Tag06UQInput B S hS) (h08FU : LP26.Tag08FU2Input B S hS)
    (h08FV1 : Tag08FVOneInput B S hS) {X : AlgebraicSpaces B S hS} {T : Triangle (D B S hS X)}
    (hT : T ∈ distTriang (D B S hS X)) (h₁ : DbCoh X T.obj₁) (h₂ : DbCoh X T.obj₂) :
    DbCoh X T.obj₃ :=
  ⟨Elliptic.dbqc_obj₃ h06 hT h₁.1 h₂.1, (h08FU X _).2 fun m =>
    h08FV1 X m T hT ((h08FU X _).1 h₁.2 (m + 1)) ((h08FU X _).1 h₂.2 m)⟩

end RelativeFM.Spaces.DescentAscent
