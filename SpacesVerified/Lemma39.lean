/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import SpacesVerified.PointsSupport
import StacksFrontier.Algebra.Homology.PseudoCoherentNakayama
import StacksFrontier.Homology.Perfect.BaseChange
import StacksFrontier.Homology.Perfect.Local
import StacksFrontier.Homology.Tor.DerivedExtensionLocalizationComp

/-!
# GL26 Lemma 3.9 over algebraic spaces (work in progress)
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.SpacesVerified.Lemma39

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

/-! ### Algebra -/

section Algebra

open CochainComplex.DerivedExtensionScalars

variable {R : Type u} [CommRing R]

/-- Extension of scalars along a bijective ring map reflects zero modules. -/
theorem isZero_extendScalars_iff_of_bijective {T : Type u} [CommRing T] (f : R →+* T)
    (hf : Function.Bijective f) (M : ModuleCat.{u} R) :
    IsZero ((ModuleCat.extendScalars.{u, u, u} f).obj M) ↔ IsZero M := by
  let _ := f.toAlgebra
  have : Module.FaithfullyFlat R T := RingHom.FaithfullyFlat.of_bijective hf
  rw [ModuleCat.isZero_iff_subsingleton, ModuleCat.isZero_iff_subsingleton]
  exact Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right R T

/-- The cohomology of a derived extension of scalars along a flat map vanishes where the
cohomology of the object does. -/
theorem isZero_homology_of_flat {T : Type u} [CommRing T] (f : R →+* T) (hf : f.Flat)
    (K : DerivedCategory (ModuleCat.{u} R)) (n : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj K)) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} T) n).obj
      ((totalDerivedExtensionScalars.{u, u, u} f).functor.obj K)) :=
  ((ModuleCat.extendScalars.{u, u, u} f).map_isZero h).of_iso
    ((RingTheory.TorIndependence.flatDerivedHomologyIso f hf n).app K)

/-- **Cohomology across a ring isomorphism.**  For `e` a ring isomorphism,
`Hⁿ(K ⊗ᴸ_R k') = 0` along `e ∘ a` iff `Hⁿ(K ⊗ᴸ_R k) = 0` along `a`. -/
theorem isZero_homology_comp_ringEquiv {k k' : Type u} [CommRing k] [CommRing k']
    (a : R →+* k) (e : k ≃+* k') (K : DerivedCategory (ModuleCat.{u} R)) (n : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} k') n).obj
        ((totalDerivedExtensionScalars.{u, u, u} (e.toRingHom.comp a)).functor.obj K)) ↔
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) n).obj
        ((totalDerivedExtensionScalars.{u, u, u} a).functor.obj K)) := by
  let N := (totalDerivedExtensionScalars.{u, u, u} a).functor.obj K
  have e₁ := (DerivedCategory.homologyFunctor (ModuleCat.{u} k') n).mapIso
    ((totalDerivedExtensionScalarsComp.{u, u} a e.toRingHom).app K).symm
  have e₂ := (RingTheory.TorIndependence.flatDerivedHomologyIso e.toRingHom
    (RingHom.Flat.of_bijective e.bijective) n).app N
  exact e₁.isZero_iff.trans (e₂.isZero_iff.trans
    (isZero_extendScalars_iff_of_bijective _ e.bijective _))

/-- A perfect object of `D(R)` is cohomologically bounded. -/
theorem isBounded_of_isPerfect {K : DerivedCategory (ModuleCat.{u} R)}
    (hK : StacksDraft.Perfect.IsPerfect K) : DerivedCategoryB.IsBounded K := by
  obtain ⟨P, a, b, ha, hb, -, -, ⟨e⟩⟩ := hK
  have hge : (DerivedCategory.Q.obj P).IsGE a := inferInstance
  have hle : (DerivedCategory.Q.obj P).IsLE b := inferInstance
  exact ⟨⟨a, fun n hn => (DerivedCategory.isZero_of_isGE _ a n hn).of_iso
      ((DerivedCategory.homologyFunctor _ n).mapIso e)⟩,
    ⟨b, fun n hn => (DerivedCategory.isZero_of_isLE _ b n hn).of_iso
      ((DerivedCategory.homologyFunctor _ n).mapIso e)⟩⟩

/-- **Stacks 068W at a prime** (GL26 Lemma 3.9, step 4): for `K ∈ D(R)` pseudo-coherent and
bounded below, if the derived fibre `K ⊗ᴸ_R κ(𝔮)` has no cohomology in low degrees, the stalk
`K ⊗ᴸ_R R_𝔮` is perfect.  This is AxiomMath's
`StacksDraft.Perfect.isPerfect_iff_isPerfect_at_primes_of_isBoundedBelow_and_stalkwise_criteria`
for the local ring `R_𝔮`, whose maximal ideal is the only one; its fibre there is the fibre of
`K` at `𝔮`, along the flat map `κ(𝔮) ⟶ κ(𝔪)`. -/
theorem isPerfect_localization_of_fibre (K : DerivedCategory (ModuleCat.{u} R))
    (hK : StacksDraft.PseudoCoherence.IsPseudoCoherent K) (q : Ideal R) [q.IsPrime]
    (hge : ∃ b : ℤ, ∀ n : ℤ, n < b →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj K))
    (h : ∃ a : ℤ, ∀ i : ℤ, i < a →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} q.ResidueField) i).obj
        ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R q.ResidueField)).functor.obj K))) :
    StacksDraft.Perfect.IsPerfect ((totalDerivedExtensionScalars.{u, u, u}
      (algebraMap R (Localization.AtPrime q))).functor.obj K) := by
  classical
  let Rq := Localization.AtPrime q
  let Kq := (totalDerivedExtensionScalars.{u, u, u} (algebraMap R Rq)).functor.obj K
  have hKq : StacksDraft.PseudoCoherence.IsPseudoCoherent Kq :=
    StacksDraft.PseudoCoherence.isPseudoCoherent_totalDerivedExtensionScalars_obj
      (totalDerivedExtensionScalars.{u, u, u} (algebraMap R Rq)) hK
  have hflat : (algebraMap R Rq).Flat :=
    RingHom.flat_algebraMap_iff.2 (IsLocalization.flat Rq q.primeCompl)
  obtain ⟨b, hb⟩ := hge
  have hKqge : ∃ c : ℤ, Kq.IsGE c := ⟨b, (DerivedCategory.isGE_iff Kq b).2 fun i hi =>
    isZero_homology_of_flat _ hflat K i (hb i hi)⟩
  obtain ⟨a, ha⟩ := h
  have hmax : ∀ m : MaximalSpectrum Rq, ∃ a : ℤ, ∀ i : ℤ, i < a →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} m.asIdeal.ResidueField) i).obj
        ((totalDerivedExtensionScalars.{u, u, u} (algebraMap Rq m.asIdeal.ResidueField)).functor.obj
          Kq)) := by
    intro m
    refine ⟨a, fun i hi => ?_⟩
    have hmprime : m.asIdeal.IsPrime := m.isMaximal.isPrime
    have hpq : q = m.asIdeal.comap (algebraMap R Rq) := by
      rw [IsLocalRing.eq_maximalIdeal m.isMaximal]
      simpa [Rq] using (Localization.AtPrime.under_maximalIdeal (I := q)).symm
    let l : q.ResidueField →+* m.asIdeal.ResidueField :=
      Ideal.ResidueField.map q m.asIdeal (algebraMap R Rq) hpq
    let g : Rq →+* m.asIdeal.ResidueField := algebraMap Rq m.asIdeal.ResidueField
    have hcomp : g.comp (algebraMap R Rq) = l.comp (algebraMap R q.ResidueField) := by
      ext x
      simp [l, g, Ideal.ResidueField.map_algebraMap]
    have hl : l.Flat := by
      rw [RingHom.Flat]
      let _ := l.toAlgebra
      infer_instance
    let N := (totalDerivedExtensionScalars.{u, u, u} (algebraMap R q.ResidueField)).functor.obj K
    let e : (totalDerivedExtensionScalars.{u, u, u} g).functor.obj Kq ≅
        (totalDerivedExtensionScalars.{u, u, u} l).functor.obj N :=
      (totalDerivedExtensionScalarsComp.{u, u} (algebraMap R Rq) g).app K ≪≫
        (eqToIso (congrArg (fun φ => (totalDerivedExtensionScalars.{u, u, u} φ).functor)
          hcomp)).app K ≪≫
        ((totalDerivedExtensionScalarsComp.{u, u} (algebraMap R q.ResidueField) l).app K).symm
    exact (isZero_homology_of_flat l hl N i (ha i hi)).of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso e)
  obtain ⟨-, hPM, -, hMF, hbdd⟩ :=
    StacksDraft.Perfect.isPerfect_iff_isPerfect_at_primes_of_isBoundedBelow_and_stalkwise_criteria.{u, u}
      Kq hKq
  exact (hbdd hKqge).2 (hPM.2 (hMF.2 hmax))

end Algebra

end RelativeFM.SpacesVerified.Lemma39
