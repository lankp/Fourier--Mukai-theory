/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.Elliptic.FibreCohomology
import Spaces.Elliptic.Central
import Spaces.Elliptic.Coherence
import Spaces.Elliptic.FibreField
import Spaces.Elliptic.FibreGlobalFunctions

/-!
# `𝒪_C` in `D^b_coh(C)`: the hypotheses of the twist theorem

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11, proof
of Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`): the spherical-twist theorem
(`RelativeFM.SphericalTwist.isEquivalence_twist`) is applied in the category
`D^b_coh(C) = (DbCoh C).FullSubcategory` (pretriangulated by `Dbcoh.isTriangulated_dbCoh`) to the
object `E = 𝒪_C` (`dbCohStructureObj`) with `d = 1`, for the fibre curve `C`: the algebraic space
`schemeSpace U` of a proper Gorenstein `K`-curve of genus one `π : C ⟶ Spec K` (Reminder 11.2,
`rem:elliptic_fibration`).  This file proves the hypotheses of that theorem about `E`, in its exact
forms:

* `fibre_isIso_of_ne_zero` (`hE₀`): every nonzero endomorphism of `E` is invertible
  (`End(𝒪_C) = H^0(C, 𝒪_C) = K`: `Elliptic.isIso_of_ne_zero`, `globalFunctionsIsField_of_isIso`,
  `IsGenusOneCurve.isIso_globalSections`);
* `fibre_exists_generator` (`θ`, `hθ`, `hθr`, `hθl`): from S2 (`StructureExtOneStatement`) and the
  centrality of `End(𝒪_C)` (`Elliptic.comp_eq_comp_shift`);
* `fibre_ext_eq_zero` (`hEn`): from S1 (`StructureExtVanishingStatement`);
* `fibre_finite` (`hfin`) and `fibre_bounded` (`hbdd`): from S3 (`FiniteCohomologyStatement`);
* `fibre_serre` (`hS`): from S4 (`SerreVanishingStatement`).

S1–S4 are open statements (`Spaces/Elliptic/FibreCohomology.lean`), taken here as arguments.

## Proof

The facts hold for `𝒪_C` in `D(𝒪_C)`; they pass to the full subcategory through its inclusion
`ι`, which is fully faithful, additive and commutes with the shift: `g ↦ ι g ≫ c` and
`a ↦ c⁻¹ ≫ ι a` (`c` the shift-commutation isomorphism of `ι` at `E`) are bijections
`Hom(F, E[n]) ≅ Hom(ιF, (ιE)[n])` and `Hom(E[n], F) ≅ Hom((ιE)[n], ιF)` compatible with zero,
sums, and composition with endomorphisms of `E` (section `Transport`, for any fully faithful
additive functor commuting with the shift).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Elliptic

open RelativeFM.Spaces RelativeFM.Spaces.Kernels

section Transport

variable {C D : Type*} [Category C] [Category D] [HasShift C ℤ] [HasShift D ℤ] (ι : C ⥤ D)
  [ι.CommShift ℤ] {E : C}

/-- A morphism `F ⟶ E[n]`, read in the target of `ι` as `ιF ⟶ (ιE)[n]`. -/
def shiftHomRight {F : C} {n : ℤ} (g : F ⟶ E⟦n⟧) : ι.obj F ⟶ (ι.obj E)⟦n⟧ :=
  ι.map g ≫ (ι.commShiftIso n).hom.app E

theorem shiftHomRight_comp {F : C} {n : ℤ} (t : F ⟶ E) (θ : E ⟶ E⟦n⟧) :
    shiftHomRight ι (t ≫ θ) = ι.map t ≫ shiftHomRight ι θ := by
  rw [shiftHomRight, shiftHomRight, Functor.map_comp, Category.assoc]

theorem shiftHomRight_comp_shift {F : C} {n : ℤ} (θ : F ⟶ E⟦n⟧) (t : E ⟶ E) :
    shiftHomRight ι (θ ≫ t⟦n⟧') = shiftHomRight ι θ ≫ (ι.map t)⟦n⟧' := by
  rw [shiftHomRight, shiftHomRight, Functor.map_comp, Category.assoc, Category.assoc,
    Functor.commShiftIso_hom_naturality]

/-- A morphism `E[n] ⟶ F`, read in the target of `ι` as `(ιE)[n] ⟶ ιF`. -/
def shiftHomLeft {F : C} {n : ℤ} (a : E⟦n⟧ ⟶ F) : (ι.obj E)⟦n⟧ ⟶ ι.obj F :=
  (ι.commShiftIso n).inv.app E ≫ ι.map a

theorem shiftHomLeft_shift_comp {F : C} {n : ℤ} (t : E ⟶ E) (a : E⟦n⟧ ⟶ F) :
    shiftHomLeft ι (t⟦n⟧' ≫ a) = (ι.map t)⟦n⟧' ≫ shiftHomLeft ι a := by
  rw [shiftHomLeft, shiftHomLeft, Functor.map_comp, ← Category.assoc,
    ← Functor.commShiftIso_inv_naturality, Category.assoc]

section Faithful

variable [ι.Faithful]

theorem shiftHomRight_injective {F : C} {n : ℤ} :
    Function.Injective (shiftHomRight ι (E := E) (F := F) (n := n)) := fun _ _ h =>
  ι.map_injective ((cancel_mono _).1 h)

theorem shiftHomLeft_injective {F : C} {n : ℤ} :
    Function.Injective (shiftHomLeft ι (E := E) (F := F) (n := n)) := fun _ _ h =>
  ι.map_injective ((cancel_epi _).1 h)

end Faithful

section Full

variable [ι.Full]

theorem shiftHomRight_surjective {F : C} {n : ℤ} :
    Function.Surjective (shiftHomRight ι (E := E) (F := F) (n := n)) := fun g =>
  ⟨ι.preimage (g ≫ (ι.commShiftIso n).inv.app E), by
    rw [shiftHomRight, Functor.map_preimage, Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id g⟩

theorem shiftHomLeft_surjective {F : C} {n : ℤ} :
    Function.Surjective (shiftHomLeft ι (E := E) (F := F) (n := n)) := fun b =>
  ⟨ι.preimage ((ι.commShiftIso n).hom.app E ≫ b), by
    rw [shiftHomLeft, Functor.map_preimage, Iso.inv_hom_id_app_assoc]⟩

end Full

section Preadditive

variable [Preadditive C] [Preadditive D] [ι.Additive]

theorem shiftHomRight_zero {F : C} {n : ℤ} : shiftHomRight ι (0 : F ⟶ E⟦n⟧) = 0 := by
  rw [shiftHomRight, Functor.map_zero, zero_comp]

theorem shiftHomLeft_zero {F : C} {n : ℤ} : shiftHomLeft ι (0 : E⟦n⟧ ⟶ F) = 0 := by
  rw [shiftHomLeft, Functor.map_zero, comp_zero]

theorem shiftHomLeft_sum {F : C} {n : ℤ} {α : Type*} (s : Finset α) (f : α → (E⟦n⟧ ⟶ F)) :
    shiftHomLeft ι (∑ a ∈ s, f a) = ∑ a ∈ s, shiftHomLeft ι (f a) := by
  rw [shiftHomLeft, Functor.map_sum, Preadditive.comp_sum]
  rfl

variable [ι.Faithful]

/-- **`hEn` passes to the source of `ι`**. -/
theorem eq_zero_of_map {n : ℤ} (h : ∀ g : ι.obj E ⟶ (ι.obj E)⟦n⟧, g = 0) (g : E ⟶ E⟦n⟧) :
    g = 0 :=
  shiftHomRight_injective ι ((h _).trans (shiftHomRight_zero ι).symm)

/-- **`hbdd` passes to the source of `ι`**, for an object `F` of the source. -/
theorem finite_of_map {F : C} (h : {n : ℤ | ∃ b : (ι.obj E)⟦n⟧ ⟶ ι.obj F, b ≠ 0}.Finite) :
    {n : ℤ | ∃ b : E⟦n⟧ ⟶ F, b ≠ 0}.Finite :=
  h.subset fun _ ⟨b, hb⟩ =>
    ⟨shiftHomLeft ι b, fun h0 =>
      hb (shiftHomLeft_injective ι (h0.trans (shiftHomLeft_zero ι).symm))⟩

variable [ι.Full]

omit [HasShift C ℤ] [HasShift D ℤ] [ι.CommShift ℤ] in
/-- **`hE₀` passes to the source of `ι`**: if every nonzero endomorphism of `ιE` is invertible, so
is every nonzero endomorphism of `E`. -/
theorem isIso_of_ne_zero_of_map (h : ∀ t : ι.obj E ⟶ ι.obj E, t ≠ 0 → IsIso t)
    (t : E ⟶ E) (ht : t ≠ 0) : IsIso t := by
  have : IsIso (ι.map t) := h _ fun h0 => ht (ι.map_injective (h0.trans (ι.map_zero _ _).symm))
  exact isIso_of_fully_faithful ι t

/-- **A generator of `Hom(E, E[n])` on both sides passes to the source of `ι`**: if `θ'` is a
nonzero morphism `ιE ⟶ (ιE)[n]` through which every morphism factors as `t ≫ θ'` and as
`θ' ≫ t[n]`, then the morphism `θ : E ⟶ E[n]` with `shiftHomRight θ = θ'` has the same
properties. -/
theorem exists_generator_of_map {n : ℤ} (θ' : ι.obj E ⟶ (ι.obj E)⟦n⟧) (hθ' : θ' ≠ 0)
    (hθr' : ∀ g : ι.obj E ⟶ (ι.obj E)⟦n⟧, ∃ t : ι.obj E ⟶ ι.obj E, g = t ≫ θ')
    (hθl' : ∀ g : ι.obj E ⟶ (ι.obj E)⟦n⟧, ∃ t : ι.obj E ⟶ ι.obj E, g = θ' ≫ t⟦n⟧') :
    ∃ θ : E ⟶ E⟦n⟧, θ ≠ 0 ∧ (∀ g : E ⟶ E⟦n⟧, ∃ t : E ⟶ E, g = t ≫ θ) ∧
      ∀ g : E ⟶ E⟦n⟧, ∃ t : E ⟶ E, g = θ ≫ t⟦n⟧' := by
  obtain ⟨θ, rfl⟩ := shiftHomRight_surjective ι θ'
  refine ⟨θ, fun h => hθ' (h ▸ shiftHomRight_zero ι), fun g => ?_, fun g => ?_⟩
  · obtain ⟨t, ht⟩ := hθr' (shiftHomRight ι g)
    obtain ⟨t, rfl⟩ := ι.map_surjective t
    exact ⟨t, shiftHomRight_injective ι (by rw [ht, shiftHomRight_comp])⟩
  · obtain ⟨t, ht⟩ := hθl' (shiftHomRight ι g)
    obtain ⟨t, rfl⟩ := ι.map_surjective t
    exact ⟨t, shiftHomRight_injective ι (by rw [ht, shiftHomRight_comp_shift])⟩

/-- **`hfin` passes to the source of `ι`**, for an object `F` of the source. -/
theorem exists_finset_of_map {F : C} {n : ℤ}
    (h : ∃ s : Finset ((ι.obj E)⟦n⟧ ⟶ ι.obj F), ∀ b : (ι.obj E)⟦n⟧ ⟶ ι.obj F,
      ∃ c : ((ι.obj E)⟦n⟧ ⟶ ι.obj F) → (ι.obj E ⟶ ι.obj E), b = ∑ a ∈ s, (c a)⟦n⟧' ≫ a) :
    ∃ s : Finset (E⟦n⟧ ⟶ F), ∀ b : E⟦n⟧ ⟶ F,
      ∃ c : (E⟦n⟧ ⟶ F) → (E ⟶ E), b = ∑ a ∈ s, (c a)⟦n⟧' ≫ a := by
  classical
  obtain ⟨s, hs⟩ := h
  choose L hL using fun b : (ι.obj E)⟦n⟧ ⟶ ι.obj F => shiftHomLeft_surjective ι (E := E) b
  refine ⟨s.image L, fun b => ?_⟩
  obtain ⟨c, hc⟩ := hs (shiftHomLeft ι b)
  refine ⟨fun a => ι.preimage (c (shiftHomLeft ι a)), shiftHomLeft_injective ι ?_⟩
  rw [hc, shiftHomLeft_sum, Finset.sum_image fun x _ y _ hxy => by rw [← hL x, ← hL y, hxy]]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [shiftHomLeft_shift_comp, hL, Functor.map_preimage, hL]

/-- **`hS` passes to the source of `ι`**, for an object `F` of the source. -/
theorem eq_zero_of_eq_zero_of_map {F : C}
    (h : (∀ (n : ℤ) (a : (ι.obj E)⟦n⟧ ⟶ ι.obj F), a = 0) →
      ∀ (n : ℤ) (b : ι.obj F ⟶ (ι.obj E)⟦n⟧), b = 0)
    (ha : ∀ (n : ℤ) (a : E⟦n⟧ ⟶ F), a = 0) (n : ℤ) (b : F ⟶ E⟦n⟧) : b = 0 := by
  refine shiftHomRight_injective ι ((h (fun m a => ?_) n _).trans (shiftHomRight_zero ι).symm)
  obtain ⟨a, rfl⟩ := shiftHomLeft_surjective ι a
  rw [ha m a, shiftHomLeft_zero]

end Preadditive

end Transport

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **`𝒪_X` as an object of `D^b_coh(X)`**, the full subcategory of `D(𝒪_X)` on the objects of
`DbCoh X` (`dbCoh_structureObj`). -/
def dbCohStructureObj (X : AlgebraicSpaces B S hS) : (DbCoh X).FullSubcategory :=
  ⟨structureObj X, dbCoh_structureObj X⟩

section Fibre

variable (U : BigFppfOver B S hS) {K : Type u} [Field K]
  (π : (BigFppfOver.toScheme B S hS).obj U ⟶ Spec (.of K)) (hπ : IsGenusOneCurve π) [IsProper π]
  [(DbCoh (schemeSpace U)).IsStableUnderShift ℤ]

include hπ

omit [(DbCoh (schemeSpace U)).IsStableUnderShift ℤ] in
/-- **`hE₀` for `𝒪_C` in `D^b_coh(C)`**: every nonzero endomorphism is invertible, for a proper
`K`-curve of genus one `π : C ⟶ Spec K` (`End(𝒪_C) = H^0(C, 𝒪_C) = K`). -/
theorem fibre_isIso_of_ne_zero (t : dbCohStructureObj (schemeSpace U) ⟶ dbCohStructureObj _)
    (ht : t ≠ 0) : IsIso t :=
  have := hπ.isIso_globalSections
  isIso_of_ne_zero_of_map (DbCoh (schemeSpace U)).ι (E := dbCohStructureObj _)
    (isIso_of_ne_zero (globalFunctionsIsField_of_isIso U π)) t ht

/-- **`θ`, `hθ`, `hθr`, `hθl` for `𝒪_C` in `D^b_coh(C)`**, from S2: a nonzero
`θ : 𝒪_C ⟶ 𝒪_C[1]` through which every morphism `𝒪_C ⟶ 𝒪_C[1]` factors as `t ≫ θ` and as
`θ ≫ t[1]` with `t` an endomorphism of `𝒪_C`. -/
theorem fibre_exists_generator (h2 : StructureExtOneStatement B S hS) :
    ∃ θ : dbCohStructureObj (schemeSpace U) ⟶ (dbCohStructureObj _)⟦(1 : ℤ)⟧, θ ≠ 0 ∧
      (∀ g : dbCohStructureObj (schemeSpace U) ⟶ (dbCohStructureObj _)⟦(1 : ℤ)⟧,
        ∃ t : dbCohStructureObj (schemeSpace U) ⟶ dbCohStructureObj _, g = t ≫ θ) ∧
      ∀ g : dbCohStructureObj (schemeSpace U) ⟶ (dbCohStructureObj _)⟦(1 : ℤ)⟧,
        ∃ t : dbCohStructureObj (schemeSpace U) ⟶ dbCohStructureObj _, g = θ ≫ t⟦(1 : ℤ)⟧' := by
  obtain ⟨θ, hθ, hθr⟩ := h2 U π hπ inferInstance
  exact exists_generator_of_map (DbCoh (schemeSpace U)).ι θ hθ hθr
    (exists_eq_comp_shift_of_exists_eq_comp θ hθr)

/-- **`hEn` for `𝒪_C` in `D^b_coh(C)`**, from S1: `Hom(𝒪_C, 𝒪_C[n]) = 0` for `n ≠ 0, 1`. -/
theorem fibre_ext_eq_zero (h1 : StructureExtVanishingStatement B S hS) (n : ℤ) (hn₀ : n ≠ 0)
    (hn₁ : n ≠ 1) (g : dbCohStructureObj (schemeSpace U) ⟶ (dbCohStructureObj _)⟦n⟧) : g = 0 :=
  eq_zero_of_map (DbCoh (schemeSpace U)).ι (E := dbCohStructureObj _)
    (h1 U π hπ inferInstance n hn₀ hn₁) g

/-- **`hfin` for `𝒪_C` in `D^b_coh(C)`**, from S3: each `Hom(𝒪_C[n], F)` is finitely generated
over `End(𝒪_C)`. -/
theorem fibre_finite (h3 : FiniteCohomologyStatement B S hS)
    (F : (DbCoh (schemeSpace U)).FullSubcategory) (n : ℤ) :
    ∃ s : Finset ((dbCohStructureObj (schemeSpace U))⟦n⟧ ⟶ F),
      ∀ b : (dbCohStructureObj (schemeSpace U))⟦n⟧ ⟶ F,
        ∃ c : ((dbCohStructureObj (schemeSpace U))⟦n⟧ ⟶ F) →
            (dbCohStructureObj (schemeSpace U) ⟶ dbCohStructureObj _),
          b = ∑ a ∈ s, (c a)⟦n⟧' ≫ a :=
  exists_finset_of_map (DbCoh (schemeSpace U)).ι ((h3 U π hπ inferInstance F.1 F.2).1 n)

/-- **`hbdd` for `𝒪_C` in `D^b_coh(C)`**, from S3: `Hom(𝒪_C[n], F) = 0` for all but finitely many
`n`. -/
theorem fibre_bounded (h3 : FiniteCohomologyStatement B S hS)
    (F : (DbCoh (schemeSpace U)).FullSubcategory) :
    {n : ℤ | ∃ b : (dbCohStructureObj (schemeSpace U))⟦n⟧ ⟶ F, b ≠ 0}.Finite :=
  finite_of_map (DbCoh (schemeSpace U)).ι (h3 U π hπ inferInstance F.1 F.2).2

/-- **`hS` for `𝒪_C` in `D^b_coh(C)`**, from S4, for `C` moreover Gorenstein: if
`Hom(𝒪_C[n], F) = 0` for all `n`, then `Hom(F, 𝒪_C[n]) = 0` for all `n`. -/
theorem fibre_serre (h4 : SerreVanishingStatement B S hS)
    (hG : IsGorenstein ((BigFppfOver.toScheme B S hS).obj U))
    (F : (DbCoh (schemeSpace U)).FullSubcategory)
    (ha : ∀ (n : ℤ) (a : (dbCohStructureObj (schemeSpace U))⟦n⟧ ⟶ F), a = 0) (n : ℤ)
    (b : F ⟶ (dbCohStructureObj (schemeSpace U))⟦n⟧) : b = 0 :=
  eq_zero_of_eq_zero_of_map (DbCoh (schemeSpace U)).ι (E := dbCohStructureObj _) (F := F)
    (h4 U π hπ inferInstance hG F.1 F.2) ha n b

end Fibre

end RelativeFM.Spaces.Elliptic
