/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.LP26.Inputs
import Spaces.Supported.CompactGeneration

/-!
# LP26 Lemma 5.5: `Hom(G, G[n]) = 0` for `n ≫ 0`, over algebraic spaces

Lank–Pauwels, *Gluing weak approximability along recollements* (LP26), §5
(`sec:proof_of_results`):

* **Lemma 5.5** (`lem:compact_ext_vanishing`): for `X` a quasi-compact quasi-separated algebraic
  space and `G` a compact object of `D_qc(X)`, there is `N` with `Hom(G, G[n]) = 0` for all
  `n > N` (`lemma_5_5`, and `lemma_5_5_dqc` with the morphisms taken in `D_qc(X)`).

Lemma 5.6 (`lem:perf_vanishing`), which needs GL26 Lemma A.4, is in
`Spaces/LP26/PerfVanishing.lean`.

## Proof

LP26 deduces Lemma 5.5 from Stacks 09M8 (compact ⇒ perfect), 08J7, 08JJ, 0GFH and 0GFI.  Here
the argument is shorter and uses what AxiomMath has: `G` is perfect (09M8,
`Tag09M8Input`), hence bounded above, `G ∈ D^{≤ m}` (`PerfectBoundedAboveInput`); by half of
Stacks 09MB (1) (`Tag09MBInput`) there is `N₀` with `Hom(G, L) = 0` for every `L ∈ D_qc(X)` with
`L ∈ D^{≤ -N₀}`; and `G[n] ∈ D^{≤ m - n} ⊆ D^{≤ -N₀}` once `n ≥ m + N₀`.

## Rendering

* `D_qc(X)` is AxiomMath's `QuasicoherentDerivedCategory`; "compact" is `IsCompactObject.{u}`
  (direct sums indexed by `Type u`, Stacks 07LS), as in `Spaces/Supported/CompactGeneration.lean`.
* The first form (`lemma_5_5`) takes the morphisms `G ⟶ G[n]` in `D(𝒪_X)`; since `D_qc(X)` is
  a full triangulated subcategory, these are the morphisms of the paper, and `lemma_5_5_dqc`
  states it with the morphisms and the shift of `D_qc(X)`.
* `X` quasi-separated is `IsAbsolutelyQuasiSeparated B S hS hZ X.1`, as in
  `Spaces/Supported/CompactGeneration.lean`.

## Assumptions

The tagged AxiomMath inputs `Tag09M8Input`, `PerfectBoundedAboveInput`, `Tag09MBInput`
(`Spaces/LP26/Inputs.lean`); nothing else.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.LP26

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance] HasDerivedCategory.standard smallEtaleRingedSite_hasSheafify
  smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

open Supported

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Quasi-coherent cohomology is stable under shifts: `H^i(E[n]) ≅ H^{i+n}(E)`. -/
theorem qcohDerived_shift (X : AlgebraicSpaces B S hS)
    {E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)} (hE : qcohDerived X E) (n : ℤ) :
    qcohDerived X (E⟦n⟧) := fun i =>
  SheafOfModules.IsQuasicoherentOnSite.of_iso
    (((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) 0).shiftIso n i (n + i)
      rfl).app E).symm (hE (n + i))

/-- **Lemma 5.5** (`lem:compact_ext_vanishing`), with the morphisms in `D(𝒪_X)`: for `X` a
quasi-compact quasi-separated algebraic space and `G` a compact object of `D_qc(X)`, there is an
integer `N` such that every morphism `G ⟶ G[n]` with `n > N` is zero.

Deviation (proof): LP26 writes `Hom(G, G[n]) = Hom(𝒪_X, RHom(G, G[n]))` (Stacks 08J7, 08JJ) and
concludes by Stacks 0GFH, 0GFI.  Here `G` is perfect (Stacks 09M8), hence bounded above, and half
of Stacks 09MB (1) bounds the degrees `n` with `Hom(G, L) ≠ 0` for `L ∈ D_qc(X)` (module
docstring, "Proof"). -/
theorem lemma_5_5 (h09M8 : Tag09M8Input B S hS) (hbd : PerfectBoundedAboveInput B S hS)
    (h09MB : Tag09MBInput B S hS) (hZ : B.Contains (⊤_ Scheme.{u}))
    (X : AlgebraicSpaces B S hS) (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (G : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (hG : IsCompactObject.{u} G) :
    ∃ N : ℤ, ∀ n : ℤ, N < n → ∀ f : G.obj ⟶ G.obj⟦n⟧, f = 0 := by
  have hP := (h09M8 hZ X hqc hqs G).1 hG
  obtain ⟨m, hm⟩ := hbd hqc G.obj hP
  obtain ⟨N₀, hN₀⟩ := h09MB hZ X hqc hqs G hG
  refine ⟨m + N₀, fun n hn f => hN₀ _ (qcohDerived_shift X G.property n) ?_ f⟩
  have := DerivedCategory.TStructure.t.isLE_shift G.obj m n (m - n) (by omega)
  exact DerivedCategory.TStructure.t.isLE_of_le _ (m - n) (-N₀) (by omega)

/-- A morphism `G ⟶ G[n]` in a full triangulated subcategory vanishes as soon as the morphisms
`G ⟶ G[n]` of the ambient category do. -/
theorem eq_zero_of_ambient {C D : Type*} [Category C] [Category D] [Preadditive C]
    [Preadditive D] [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D) [F.Additive] [F.CommShift ℤ]
    [F.Faithful] (G : C) (n : ℤ) (h : ∀ g : F.obj G ⟶ (F.obj G)⟦n⟧, g = 0) (f : G ⟶ G⟦n⟧) :
    f = 0 := by
  apply F.map_injective
  rw [Functor.map_zero, ← cancel_mono ((F.commShiftIso n).hom.app G), zero_comp]
  exact h _

/-- **Lemma 5.5** (`lem:compact_ext_vanishing`), with the morphisms and the shift of `D_qc(X)`:
for `X` a quasi-compact quasi-separated algebraic space and `G` a compact object of `D_qc(X)`,
`Hom_{D_qc(X)}(G, G[n]) = 0` for all `n > N`.  The triangulated structure of `D_qc(X)` is the
`Prop` instance of Stacks 06UQ (`Supported.isTriangulated_qcohDerived`). -/
theorem lemma_5_5_dqc (h09M8 : Tag09M8Input B S hS) (hbd : PerfectBoundedAboveInput B S hS)
    (h09MB : Tag09MBInput B S hS) (hZ : B.Contains (⊤_ Scheme.{u}))
    (X : AlgebraicSpaces B S hS) [(qcohDerived X).IsTriangulated]
    (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (G : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (hG : IsCompactObject.{u} G) :
    ∃ N : ℤ, ∀ n : ℤ, N < n → ∀ f : G ⟶ G⟦n⟧, f = 0 := by
  obtain ⟨N, hN⟩ := lemma_5_5 h09M8 hbd h09MB hZ X hqc hqs G hG
  exact ⟨N, fun n hn f => eq_zero_of_ambient (qcohDerived X).ι G n (hN n hn) f⟩

end RelativeFM.Spaces.LP26
