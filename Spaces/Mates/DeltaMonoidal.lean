/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.Mates.MonoidalClosed
import Spaces.QuasiPerfectRest.Proposition512
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedSheafHomTriangulated

/-!
# Lemma 2.13, "closed `Δ`-category": `⊗^L` and `𝐑𝓗om` commute with the shifts

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
**Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`): "`X^* = X_* = D_qc(X)`, which is a closed
`Δ`-category with product `⊗` and internal Hom `𝐑𝓗om(E, -)`" (Lipman (3.5.1)–(3.5.2); Stacks
0FPK–0FPN).  This file proves that the product and the internal Hom are `Δ`-functors in each
variable and that the tensor–Hom adjunction is compatible with the shifts, on `D(𝒪_X)` and on
`D_qc(X)`.  The compatibility of the associativity, unit and symmetry constraints with the shifts
is the statement `MonoidalShiftStatement`, not proved here.

## Main results

On `D(𝒪_X)`, for an algebraic space `X`:
* `tensorCommShift₂`: `⊗^L` is a `Δ`-bifunctor (Mathlib's `Functor.CommShift₂Int`, with the
  Koszul sign of the two variables): AxiomMath's `DerivedTensorProduct.commShift₂` (Stacks 06YU);
  its one-variable halves are the instances `QuasiPerfectRest.tensorObj_commShift`,
  `tensorFlipObj_commShift` (`tensorCommShift₂_commShiftObj`, `tensorCommShift₂_commShiftFlipObj`);
* `sheafHomCommShift`, `tensorSheafHomAdj_commShift`: `R𝓗om(E, -)` commutes with the shifts, as
  the right adjoint of `- ⊗^L E` (Mathlib's `Adjunction.rightAdjointCommShift`), and the adjunction
  `- ⊗^L E ⊣ R𝓗om(E, -)` (Stacks 08J8) is compatible with the shifts;
* `sheafHom_flip_isTriangulated`: `R𝓗om(-, M) : D(𝒪_X)ᵒᵖ ⥤ D(𝒪_X)` commutes with the shifts and
  is triangulated (Stacks 08JC, contravariant variable): AxiomMath's
  `commShift_smallEtaleDerivedSheafHom_flip_obj`, `isTriangulated_smallEtaleDerivedSheafHom_flip_obj`,
  for the shift of `CategoryTheory.Pretriangulated.Opposite`.

On `D_qc(X)` (a triangulated subcategory, Stacks 06UQ), with a coherator `adj : i ⊣ Q`:
* `qcHomCommShift`, `tensorQcRightQcHomAdj_commShift`: `𝐑𝓗om(E, -)` and the adjunction
  `- ⊗^L E ⊣ 𝐑𝓗om(E, -)` of Lemma 2.11;
* `qcHomFlip`, `qcHomFlipCommShift`: `𝐑𝓗om(-, M) = Q ∘ R𝓗om(i -, i M)`, the composite of
  `iᵒᵖ`, `R𝓗om(-, i M)` and `Q`, each commuting with the shifts (`Q` as the right adjoint of `i`).

## Inputs

`Spaces.Tag08F5Input` (Stacks 08F5), `Spaces.Tag06UQInput` (Stacks 06UQ, for `D_qc`).

## Non-vacuity

The structures exist for every algebraic space (on `D_qc`, with the coherator of Stacks 0CR4 for
quasi-compact quasi-separated spaces, `coheratorAdj`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.Space Opposite CategoryTheory.Pretriangulated.Opposite

namespace RelativeFM.Spaces.Mates

open RelativeFM.Spaces.QuasiPerfectRest

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### `D(𝒪_X)` -/

section D

variable (X : AlgebraicSpaces B S hS)

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), `Δ`, the product: `⊗^L` on `D(𝒪_X)` is a
`Δ`-bifunctor, commuting with the shifts in each variable coherently, with the Koszul sign of
Mathlib's `Functor.CommShift₂Int` (AxiomMath's `DerivedTensorProduct.commShift₂`). -/
@[instance_reducible]
def tensorCommShift₂ : (tensor X).CommShift₂Int :=
  (smallEtaleDerivedTensorProduct B S hS X).commShift₂

/-- The shift structure of `M ⊗^L -` read off `tensorCommShift₂` is that of
`QuasiPerfectRest.tensorObj_commShift`. -/
theorem tensorCommShift₂_commShiftObj (M : D B S hS X) :
    (tensorCommShift₂ X).commShiftObj M = tensorObj_commShift M :=
  rfl

/-- The shift structure of `- ⊗^L E` read off `tensorCommShift₂` is that of
`QuasiPerfectRest.tensorFlipObj_commShift`. -/
theorem tensorCommShift₂_commShiftFlipObj (E : D B S hS X) :
    (tensorCommShift₂ X).commShiftFlipObj E = tensorFlipObj_commShift E :=
  rfl

variable {X}

/-- **Lemma 2.13**, `Δ`, the internal Hom in its covariant variable: `R𝓗om(E, -)` on `D(𝒪_X)`
commutes with the shifts, as the right adjoint of `- ⊗^L E` (Stacks 08J8;
Mathlib's `Adjunction.rightAdjointCommShift`). -/
@[instance_reducible]
def sheafHomCommShift (E : D B S hS X) : ((sheafHom X).obj (op E)).CommShift ℤ :=
  (tensorSheafHomAdj E).rightAdjointCommShift ℤ

/-- **Lemma 2.13**, `Δ`, the tensor–Hom adjunction: `- ⊗^L E ⊣ R𝓗om(E, -)` on `D(𝒪_X)` is
compatible with the shifts (its unit and counit are morphisms of `Δ`-functors). -/
theorem tensorSheafHomAdj_commShift (E : D B S hS X) :
    letI := sheafHomCommShift E
    (tensorSheafHomAdj E).CommShift ℤ :=
  (tensorSheafHomAdj E).commShift_of_leftAdjoint ℤ

/-- `R𝓗om(E, -)` on `D(𝒪_X)` is triangulated. -/
theorem sheafHom_isTriangulated (E : D B S hS X) :
    letI := sheafHomCommShift E
    ((sheafHom X).obj (op E)).IsTriangulated := by
  let := sheafHomCommShift E
  have := tensorSheafHomAdj_commShift E
  exact (tensorSheafHomAdj E).isTriangulated_rightAdjoint

/-- **Lemma 2.13**, `Δ`, the internal Hom in its contravariant variable (Stacks 08JC):
`R𝓗om(-, M) : D(𝒪_X)ᵒᵖ ⥤ D(𝒪_X)` commutes with the shifts (`R𝓗om(K⟦-n⟧, M) ≅ R𝓗om(K, M)⟦n⟧`,
coherently in `n`) and is triangulated, for the shift and triangulation of `D(𝒪_X)ᵒᵖ` of
`CategoryTheory.Pretriangulated.Opposite`: AxiomMath's
`isTriangulated_smallEtaleDerivedSheafHom_flip_obj`, with its shift structure
`commShift_smallEtaleDerivedSheafHom_flip_obj`. -/
theorem sheafHom_flip_isTriangulated (M : D B S hS X) :
    ((sheafHom X).flip.obj M).IsTriangulated :=
  isTriangulated_smallEtaleDerivedSheafHom_flip_obj B S hS X M

end D

/-! ### `D_qc(X)` -/

section Dqc

variable (h08F5 : Tag08F5Input B S hS) {X : AlgebraicSpaces B S hS} [(Dqc X).IsTriangulated]
  {Q : D B S hS X ⥤ (Dqc X).FullSubcategory} (adj : (Dqc X).ι ⊣ Q)

/-- **Lemma 2.13**, `Δ`, the internal Hom of `D_qc(X)` in its covariant variable:
`𝐑𝓗om(E, -)` of Lemma 2.11 commutes with the shifts, as the right adjoint of `- ⊗^L E`
(`QuasiPerfectRest.tensorQcRight_commShift`). -/
@[instance_reducible]
def qcHomCommShift (E : (Dqc X).FullSubcategory) : (qcHom adj E).CommShift ℤ :=
  (tensorQcRightQcHomAdj h08F5 adj E).rightAdjointCommShift ℤ

/-- **Lemma 2.13**, `Δ`, the tensor–Hom adjunction of `D_qc(X)` (Lemma 2.11) is compatible with
the shifts. -/
theorem tensorQcRightQcHomAdj_commShift (E : (Dqc X).FullSubcategory) :
    letI := qcHomCommShift h08F5 adj E
    (tensorQcRightQcHomAdj h08F5 adj E).CommShift ℤ :=
  (tensorQcRightQcHomAdj h08F5 adj E).commShift_of_leftAdjoint ℤ

/-- `𝐑𝓗om(-, M) = Q ∘ R𝓗om(i -, i M) : D_qc(X)ᵒᵖ ⥤ D_qc(X)`, for a coherator `Q`, the internal Hom
of Lemma 2.11 in its contravariant variable (`qcHomFlip_obj`). -/
abbrev qcHomFlip (Q : D B S hS X ⥤ (Dqc X).FullSubcategory) (M : (Dqc X).FullSubcategory) :
    (Dqc X).FullSubcategoryᵒᵖ ⥤ (Dqc X).FullSubcategory :=
  (Dqc X).ι.op ⋙ (sheafHom X).flip.obj M.obj ⋙ Q

omit [(Dqc X).IsTriangulated] in
/-- `qcHomFlip Q M` at `E` is `𝐑𝓗om(E, M) = (qcHom adj E).obj M`. -/
theorem qcHomFlip_obj (M E : (Dqc X).FullSubcategory) :
    (qcHomFlip Q M).obj (op E) = (qcHom adj E).obj M :=
  rfl

/-- **Lemma 2.13**, `Δ`, the internal Hom of `D_qc(X)` in its contravariant variable:
`𝐑𝓗om(-, M)` commutes with the shifts, as the composite of `iᵒᵖ`, `R𝓗om(-, i M)` (Stacks 08JC,
`sheafHom_flip_isTriangulated`) and the coherator `Q` (the right adjoint of the triangulated
inclusion `i`, Mathlib's `Adjunction.rightAdjointCommShift`). -/
@[instance_reducible]
def qcHomFlipCommShift (M : (Dqc X).FullSubcategory) : (qcHomFlip Q M).CommShift ℤ :=
  letI := adj.rightAdjointCommShift ℤ
  inferInstance

/-- `𝐑𝓗om(-, M)` on `D_qc(X)` is triangulated. -/
theorem qcHomFlip_isTriangulated (M : (Dqc X).FullSubcategory) :
    letI := qcHomFlipCommShift adj M
    (qcHomFlip Q M).IsTriangulated := by
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have : Q.IsTriangulated := adj.isTriangulated_rightAdjoint
  have := sheafHom_flip_isTriangulated M.obj
  exact (inferInstance : ((Dqc X).ι.op ⋙ (sheafHom X).flip.obj M.obj ⋙ Q).IsTriangulated)

end Dqc

/-! ### The constraints -/

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), "closed `Δ`-category", **the constraints**
(Lipman (3.5.2); Stacks 0FPK–0FPN), as a statement: for an algebraic space `X`, the associativity,
unit and symmetry constraints of the symmetric monoidal category `D(𝒪_X)` (`monoidalD`,
`symmetricD`, Stacks 0FPT) commute with the shifts, in each variable, for the shift structures of
`X ⊗^L -` and `- ⊗^L Y` of `tensorCommShift₂` (`tensorObj_commShift`, `tensorFlipObj_commShift`):
1. `α_{E,F,-} : (E ⊗ F) ⊗ - ≅ E ⊗ (F ⊗ -)` (`tensorLeftTensor`) and
   `α_{-,E,F} : (- ⊗ E) ⊗ F ≅ - ⊗ (E ⊗ F)` (`tensorRightTensor`);
2. `λ : 𝒪 ⊗ - ≅ -` and `ρ : - ⊗ 𝒪 ≅ -` (`leftUnitorNatIso`, `rightUnitorNatIso`);
3. `β_{E,-} : E ⊗ - ≅ - ⊗ E` (`BraidedCategory.tensorLeftIsoTensorRight`).

**Not proved.**  The per-variable form is the right one, with the Koszul convention of
`Functor.CommShift₂Int` and without a sign correction: on the models (total complexes) the symmetry
and the associator commute with the shifts in exactly this form
(`Spaces/Mates/ComplexTensorShift.lean`: `commShift_mapBifunctorFlipNatIso`,
`mapBifunctorAssociator_shift₃`, `mapBifunctorAssociator_shift₁`).

A route to a proof, not pursued.  `monoidalD X` is AxiomMath's `DerivedTensorProduct.monoidal`,
the `reseat` of `DerivedMonoidalGeneral.derivedMonoidal` (the `LocalizedMonoidal` of the K-flat
part of the homotopy category at the quasi-isomorphisms, `KFlatMonoidal.derivedMonoidal`) along
`monoidalTensorIso`.  Each clause would follow in three links: (i) the constraint of total
complexes commutes with the shifts (done for the associator and the symmetry in
`ComplexTensorShift`; the unitors carry no sign); (ii) descent to the localization, testing on
K-flat complexes (AxiomMath's `DetectingCommShift`, in the closure); (iii) transfer through the
`reseat`, which needs `monoidalTensorIso` to commute with the shifts in each variable.  What
AxiomMath has: for the non-general development `canonicalDerivedMonoidal` (a different structure,
not identified with `monoidalD`), the right unitor (`commShift_canonicalRightUnitor`) and link
(iii) (`canonicalDerivedTensorProduct_commShift₂_eq`, `canonicalTensorIso_commShift₂`); the shifted
unitors on a ringed site (`DerivedTensor/ShiftedUnitorNaturality`, `RightUnitTransCommShift`); for
derived categories of abelian categories, `CurriedTensorCommShift`, `DerivedTensorIsoCommShift`;
all outside the import closure of `Spaces`, and nothing for the associator or the symmetry.

Deviation (statement): GL26 asks for a closed `Δ`-category in Lipman's sense; here the compatibility
of the constraints with the shifts is rendered one variable at a time (each constraint, read as a
natural isomorphism in one variable, is a morphism of `Δ`-functors), not as a single coherence of
trifunctors, which Mathlib does not define. -/
def MonoidalShiftStatement (X : AlgebraicSpaces B S hS) : Prop :=
  letI := monoidalD X
  letI := (symmetricD X).toBraidedCategory
  letI : ∀ E : D B S hS X, (tensorLeft E).CommShift ℤ := fun E => tensorObj_commShift E
  letI : ∀ E : D B S hS X, (tensorRight E).CommShift ℤ := fun E => tensorFlipObj_commShift E
  (∀ E F : D B S hS X, NatTrans.CommShift (tensorLeftTensor E F).hom ℤ) ∧
  (∀ E F : D B S hS X, NatTrans.CommShift (tensorRightTensor E F).hom ℤ) ∧
  NatTrans.CommShift (F₁ := tensorLeft (𝟙_ (D B S hS X))) (leftUnitorNatIso (D B S hS X)).hom ℤ ∧
  NatTrans.CommShift (F₁ := tensorRight (𝟙_ (D B S hS X))) (rightUnitorNatIso (D B S hS X)).hom ℤ ∧
  (∀ E : D B S hS X, NatTrans.CommShift (BraidedCategory.tensorLeftIsoTensorRight E).hom ℤ)

end RelativeFM.Spaces.Mates
