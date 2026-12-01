/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Mathlib.Algebra.Homology.BifunctorShift
import Mathlib.Algebra.Homology.BifunctorFlip
import Mathlib.Algebra.Homology.BifunctorAssociator
import Mathlib.Tactic.Ring

/-!
# The symmetry and the associator of total complexes commute with the shifts

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
**Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), "closed `Δ`-category" (Lipman (3.5.2); Stacks
0FPK–0FPN), at the level of complexes: for additive bifunctors and the total complexes of
Mathlib (`HomologicalComplex.mapBifunctor`, shape `up ℤ`), with Mathlib's sign conventions
(`mapBifunctorShift₁Iso` without sign, `mapBifunctorShift₂Iso` with the sign `(-1)^{pn}`):

* `commShift_mapBifunctorFlipNatIso`: the symmetry `F(K₁, -) ≅ F.flip(-, K₁)` is a morphism of
  `Δ`-functors;
* `mapBifunctorAssociator_shift₃`, `mapBifunctorAssociator_shift₁`: the associator
  `(K₁ ⊗ K₂) ⊗ K₃ ≅ K₁ ⊗ (K₂ ⊗ K₃)` is compatible with the shifts of `K₃` and of `K₁`.

These are the clauses of `MonoidalShiftStatement` (`Spaces/Mates/DeltaMonoidal.lean`) on the
models of the derived tensor product; in particular they confirm that the per-variable form of
that statement holds with the Koszul convention of `Functor.CommShift₂Int`, without a sign
correction.  Mathlib has neither statement.

## Non-vacuity

No hypothesis beyond additivity and the existence of the total complexes (true for cochain
complexes of modules, `Mathlib.Algebra.Homology.Monoidal`).
-/

open CategoryTheory Limits HomologicalComplex

namespace RelativeFM.Spaces.Mates

section Symmetry

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D]
  [Preadditive C₁] [Preadditive C₂] [Preadditive D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ (X₁ : C₁), (F.obj X₁).Additive]
  [∀ (K₁ : CochainComplex C₁ ℤ) (K₂ : CochainComplex C₂ ℤ),
    CochainComplex.HasMapBifunctor K₁ K₂ F]
  [∀ (K₂ : CochainComplex C₂ ℤ) (K₁ : CochainComplex C₁ ℤ),
    CochainComplex.HasMapBifunctor K₂ K₁ F.flip]
  [∀ X₂ : C₂, (F.flip.obj X₂).Additive] [F.flip.Additive]

/-- The symmetry `K₁ ⊗ K₂ ≅ K₂ ⊗ K₁` of total complexes (Mathlib's `mapBifunctorFlipIso`, with the
Koszul sign `(-1)^{pq}` on the summand `(p, q)`), as a natural isomorphism in `K₂` from
`F(K₁, -)` to `F.flip(-, K₁)`. -/
noncomputable def mapBifunctorFlipNatIso (K₁ : CochainComplex C₁ ℤ) :
    F.map₂CochainComplex.obj K₁ ≅ F.flip.map₂CochainComplex.flip.obj K₁ :=
  NatIso.ofComponents (fun K₂ => (HomologicalComplex.mapBifunctorFlipIso K₁ K₂ F _).symm)
    (fun {X Y} φ => by
      have h := HomologicalComplex.mapBifunctorFlipIso_hom_naturality (𝟙 K₁) φ F (ComplexShape.up ℤ)
      have h' := congrArg (fun t => (HomologicalComplex.mapBifunctorFlipIso K₁ X F _).inv ≫ t ≫
        (HomologicalComplex.mapBifunctorFlipIso K₁ Y F _).inv) h
      simp only [Iso.inv_hom_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id] at h'
      exact h'.symm)

/-- **The symmetry of total complexes commutes with the shifts, one variable at a time**: for fixed
`K₁`, the symmetry `F(K₁, -) ≅ F.flip(-, K₁)` is a morphism of `Δ`-functors, for the shift of the
second variable of `F` (Mathlib's `mapBifunctorShift₂Iso`, sign `(-1)^{pn}`) and of the first
variable of `F.flip` (`mapBifunctorShift₁Iso`, no sign).  On the summand `(p, q)` both composites
carry the sign `(-1)^{pq}`: `(-1)^{pn} (-1)^{p(q+n)} = (-1)^{pq}`. -/
theorem commShift_mapBifunctorFlipNatIso (K₁ : CochainComplex C₁ ℤ) :
    NatTrans.CommShift (mapBifunctorFlipNatIso F K₁).hom ℤ where
  shift_comm n := by
    ext K₂ d
    dsimp [mapBifunctorFlipNatIso]
    rw [Functor.commShiftIso_map₂CochainComplex_hom_app,
      Functor.commShiftIso_map₂CochainComplex_flip_hom_app]
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q h
    dsimp at h
    change _ ≫ _ ≫ (HomologicalComplex.mapBifunctorFlipIso K₁ K₂ F _).inv.f (d + n) =
      _ ≫ (HomologicalComplex.mapBifunctorFlipIso K₁ _ F _).inv.f d ≫ _
    erw [CochainComplex.ι_mapBifunctorShift₂Iso_hom_f_assoc _ _ F n p q d h (q + n) (d + n) rfl rfl]
    erw [HomologicalComplex.ι_mapBifunctorFlipIso_inv_assoc]
    rw [Linear.units_smul_comp, Linear.units_smul_comp]
    erw [CochainComplex.ι_mapBifunctorShift₁Iso_hom_f _ _ F.flip n q p d (by lia) (q + n) (d + n)
      rfl rfl]
    simp only [CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
      Iso.refl_inv, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
      Linear.units_smul_comp, Category.assoc, Linear.comp_units_smul, NatTrans.id_app, smul_smul]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    simp only [NatTrans.id_app, Category.id_comp]
    erw [HomologicalComplex.ι_mapBifunctorFlipIso_inv]
    have hσ : ∀ a b : ℤ, (ComplexShape.up ℤ).σ (ComplexShape.up ℤ) (ComplexShape.up ℤ) a b =
        (a * b).negOnePow := fun _ _ => rfl
    erw [Category.id_comp]
    rw [smul_smul, hσ, hσ, ← Int.negOnePow_add,
      show p * n + p * (q + n) = p * q + 2 * (p * n) by ring, Int.negOnePow_add,
      Int.negOnePow_two_mul, mul_one]

end Symmetry

section Associator

variable {C₁ C₂ C₃ C₁₂ C₂₃ C₄ : Type*} [Category C₁] [Category C₂] [Category C₃]
  [Category C₁₂] [Category C₂₃] [Category C₄]
  [Preadditive C₁] [Preadditive C₂] [Preadditive C₃] [Preadditive C₁₂] [Preadditive C₂₃]
  [Preadditive C₄]
  {F₁₂ : C₁ ⥤ C₂ ⥤ C₁₂} {G : C₁₂ ⥤ C₃ ⥤ C₄} {F : C₁ ⥤ C₂₃ ⥤ C₄} {G₂₃ : C₂ ⥤ C₃ ⥤ C₂₃}
  (associator : bifunctorComp₁₂ F₁₂ G ≅ bifunctorComp₂₃ F G₂₃)
  [F₁₂.Additive] [∀ X, (F₁₂.obj X).Additive] [G.Additive] [∀ X, (G.obj X).Additive]
  [F.Additive] [∀ X, (F.obj X).Additive] [G₂₃.Additive] [∀ X, (G₂₃.obj X).Additive]
  [∀ (K₁ : CochainComplex C₁ ℤ) (K₂ : CochainComplex C₂ ℤ),
    CochainComplex.HasMapBifunctor K₁ K₂ F₁₂]
  [∀ (K₁₂ : CochainComplex C₁₂ ℤ) (K₃ : CochainComplex C₃ ℤ),
    CochainComplex.HasMapBifunctor K₁₂ K₃ G]
  [∀ (K₁ : CochainComplex C₁ ℤ) (K₂₃ : CochainComplex C₂₃ ℤ),
    CochainComplex.HasMapBifunctor K₁ K₂₃ F]
  [∀ (K₂ : CochainComplex C₂ ℤ) (K₃ : CochainComplex C₃ ℤ),
    CochainComplex.HasMapBifunctor K₂ K₃ G₂₃]
  [∀ (K₁ : CochainComplex C₁ ℤ) (K₂ : CochainComplex C₂ ℤ) (K₃ : CochainComplex C₃ ℤ),
    HasGoodTrifunctor₁₂Obj F₁₂ G K₁ K₂ K₃ (ComplexShape.up ℤ) (ComplexShape.up ℤ)]
  [∀ (K₁ : CochainComplex C₁ ℤ) (K₂ : CochainComplex C₂ ℤ) (K₃ : CochainComplex C₃ ℤ),
    HasGoodTrifunctor₂₃Obj F G₂₃ K₁ K₂ K₃ (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ)]

set_option maxHeartbeats 1000000 in
/-- **The associator of total complexes commutes with the shifts of the third variable**: the
shift of `(K₁ ⊗ K₂) ⊗ K₃` in `K₃` (sign `(-1)^{(p₁+p₂)n}`) and the shift of `K₁ ⊗ (K₂ ⊗ K₃)` in
`K₃`, through `K₂ ⊗ K₃` (signs `(-1)^{p₂ n}` and `(-1)^{p₁ n}`), are compatible with Mathlib's
`mapBifunctorAssociator` (no sign). -/
theorem mapBifunctorAssociator_shift₃ (K₁ : CochainComplex C₁ ℤ) (K₂ : CochainComplex C₂ ℤ)
    (K₃ : CochainComplex C₃ ℤ) (n : ℤ) :
    (CochainComplex.mapBifunctorShift₂Iso (mapBifunctor K₁ K₂ F₁₂ (ComplexShape.up ℤ)) K₃ G n).hom ≫
      (shiftFunctor _ n).map (mapBifunctorAssociator associator K₁ K₂ K₃ (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) (ComplexShape.up ℤ)).hom =
    (mapBifunctorAssociator associator K₁ K₂ (K₃⟦n⟧) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) (ComplexShape.up ℤ)).hom ≫
      mapBifunctorMap (𝟙 K₁) (CochainComplex.mapBifunctorShift₂Iso K₂ K₃ G₂₃ n).hom F _ ≫
      (CochainComplex.mapBifunctorShift₂Iso K₁ (mapBifunctor K₂ K₃ G₂₃ (ComplexShape.up ℤ)) F n).hom := by
  ext d : 1
  apply mapBifunctor₁₂.hom_ext (c₁₂ := ComplexShape.up ℤ)
  intro p₁ p₂ p₃ h
  have h' : p₁ + p₂ + p₃ = d := h
  simp only [HomologicalComplex.comp_f, CochainComplex.shiftFunctor_map_f']
  dsimp only [mapBifunctorAssociator, Hom.isoOfComponents]
  rw [ι_mapBifunctorAssociatorX_hom_assoc]
  rw [mapBifunctor₁₂.ι_eq _ _ _ _ _ _ _ p₁ p₂ p₃ (p₁ + p₂) d rfl h', Category.assoc,
    CochainComplex.ι_mapBifunctorShift₂Iso_hom_f_assoc _ _ G n (p₁ + p₂) p₃ d h' (p₃ + n) (d + n)
      rfl rfl]
  simp only [CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
    Iso.refl_inv, Category.id_comp, Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc,
    CategoryTheory.Functor.map_id]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  erw [← Category.assoc ((G.map _).app _), ← mapBifunctor₁₂.ι_eq _ _ _ _ _ _ _ p₁ p₂ (p₃ + n)
    (p₁ + p₂) (d + n) rfl (show p₁ + p₂ + (p₃ + n) = d + n by lia)]
  rw [ι_mapBifunctorAssociatorX_hom]
  rw [mapBifunctor₂₃.ι_eq _ _ _ _ _ _ _ _ p₁ p₂ p₃ (p₂ + p₃) d rfl
    (show p₁ + (p₂ + p₃) = d by lia), Category.assoc, ι_mapBifunctorMap_assoc]
  simp only [HomologicalComplex.id_f, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp]
  rw [← Functor.map_comp_assoc, CochainComplex.ι_mapBifunctorShift₂Iso_hom_f _ _ G₂₃ n p₂ p₃
    (p₂ + p₃) rfl (p₃ + n) (p₂ + p₃ + n) rfl rfl]
  rw [CochainComplex.ι_mapBifunctorShift₂Iso_hom_f _ _ F n p₁ (p₂ + p₃) d
    (show p₁ + (p₂ + p₃) = d by lia) (p₂ + p₃ + n) (d + n) rfl rfl]
  simp only [CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
    Iso.refl_inv, Category.id_comp, Category.comp_id, Linear.units_smul_comp,
    Linear.comp_units_smul, Category.assoc, Functor.map_units_smul, Functor.map_comp]
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  erw [← mapBifunctor₂₃.ι_eq F G₂₃ K₁ K₂ K₃ (ComplexShape.up ℤ) _ _ p₁ p₂ (p₃ + n) (p₂ + p₃ + n) (d + n)
    (show p₂ + (p₃ + n) = p₂ + p₃ + n by lia) (show p₁ + (p₂ + p₃ + n) = d + n by lia)]
  rw [smul_smul, ← Int.negOnePow_add, add_mul]
  rfl

set_option maxHeartbeats 1000000 in
/-- **The associator of total complexes commutes with the shifts of the first variable** (no sign
on either side: the shifts of the first variable of total complexes carry no sign). -/
theorem mapBifunctorAssociator_shift₁ (K₁ : CochainComplex C₁ ℤ) (K₂ : CochainComplex C₂ ℤ)
    (K₃ : CochainComplex C₃ ℤ) (n : ℤ) :
    mapBifunctorMap (CochainComplex.mapBifunctorShift₁Iso K₁ K₂ F₁₂ n).hom (𝟙 K₃) G _ ≫
      (CochainComplex.mapBifunctorShift₁Iso (mapBifunctor K₁ K₂ F₁₂ (ComplexShape.up ℤ)) K₃ G n).hom ≫
      (shiftFunctor _ n).map (mapBifunctorAssociator associator K₁ K₂ K₃ (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) (ComplexShape.up ℤ)).hom =
    (mapBifunctorAssociator associator (K₁⟦n⟧) K₂ K₃ (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) (ComplexShape.up ℤ)).hom ≫
      (CochainComplex.mapBifunctorShift₁Iso K₁ (mapBifunctor K₂ K₃ G₂₃ (ComplexShape.up ℤ)) F n).hom := by
  ext d : 1
  apply mapBifunctor₁₂.hom_ext (c₁₂ := ComplexShape.up ℤ)
  intro p₁ p₂ p₃ h
  have h' : p₁ + p₂ + p₃ = d := h
  simp only [HomologicalComplex.comp_f, CochainComplex.shiftFunctor_map_f']
  dsimp only [mapBifunctorAssociator, Hom.isoOfComponents]
  rw [ι_mapBifunctorAssociatorX_hom_assoc]
  rw [mapBifunctor₁₂.ι_eq _ _ _ _ _ _ _ p₁ p₂ p₃ (p₁ + p₂) d rfl h', Category.assoc,
    ι_mapBifunctorMap_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
    CochainComplex.ι_mapBifunctorShift₁Iso_hom_f _ _ F₁₂ n p₁ p₂ (p₁ + p₂) rfl (p₁ + n)
      (p₁ + p₂ + n) rfl rfl]
  simp only [HomologicalComplex.id_f, CategoryTheory.Functor.map_id, Category.comp_id,
    Category.id_comp]
  rw [CochainComplex.ι_mapBifunctorShift₁Iso_hom_f_assoc _ _ G n (p₁ + p₂) p₃ d h' (p₁ + p₂ + n)
    (d + n) rfl rfl]
  rw [mapBifunctor₂₃.ι_eq F G₂₃ _ K₂ K₃ (ComplexShape.up ℤ) _ _ p₁ p₂ p₃ (p₂ + p₃) d rfl
    (show p₁ + (p₂ + p₃) = d by lia), Category.assoc,
    CochainComplex.ι_mapBifunctorShift₁Iso_hom_f _ _ F n p₁ (p₂ + p₃) d (by lia) (p₁ + n)
    (d + n) rfl rfl]
  simp only [CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
    Iso.refl_inv, Category.id_comp, Category.comp_id, Category.assoc, Functor.map_comp,
    NatTrans.comp_app]
  erw [CategoryTheory.Functor.map_id, NatTrans.id_app, CategoryTheory.Functor.map_id,
    NatTrans.id_app, Category.id_comp, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp]
  erw [← Category.assoc ((G.map _).app _), ← mapBifunctor₁₂.ι_eq _ _ _ _ _ _ _ (p₁ + n) p₂ p₃
    (p₁ + p₂ + n) (d + n) (show p₁ + n + p₂ = p₁ + p₂ + n by lia)
    (show p₁ + p₂ + n + p₃ = d + n by lia)]
  rw [ι_mapBifunctorAssociatorX_hom]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  erw [← mapBifunctor₂₃.ι_eq F G₂₃ K₁ K₂ K₃ (ComplexShape.up ℤ) _ _ (p₁ + n) p₂ p₃ (p₂ + p₃) (d + n)
    rfl (show p₁ + n + (p₂ + p₃) = d + n by lia)]
  rfl

end Associator

end RelativeFM.Spaces.Mates
