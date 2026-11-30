/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.BaseChangeAdjoints.Inputs
import Spaces.BaseChangeAdjoints.MonoidalMate
import Spaces.Mates.MonoidalPull
import Spaces.BaseChange.Cube

/-!
# The base change map `θ_□` is monoidal (Stacks 0H9A, cup products)

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), proof of
**Lemma 9.2** (`lem:base_change_relative_dualizing_complex`): the left boundary of the diagram
`diag:relative_dual_base_change_compatibility` uses that the base change map
`α = θ_□ : Lg^* Rf_* ⟶ Rf'_* L(g')^*` (Stacks 07A7) is compatible with the relative cup products
`Rf_*A ⊗ Rf_*A' ⟶ Rf_*(A ⊗ A')` (Stacks 0B6C, 0H9A).  This is formal once the pseudofunctoriality
of `L(-)^*` is monoidal (GL26 Lemma 2.13, `lem:spacey_Lipman_Hashimoto`, monoidal part):

* `isMonoidal_moduleCompIso_hom`: the compositor `d_{f,g} : Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` of Stacks
  0D6D is a monoidal natural isomorphism, for the monoidal structures `pullMonoidal` (Stacks 07A4);
* `isMonoidal_mate_comparison`: hence (doctrinal adjunction, `isMonoidal_mateEquiv`) its mate
  `θ_□` is monoidal for the lax monoidal structures of `Rf_*`, `Rf'_*` as right adjoints
  (`Adjunction.rightAdjointLaxMonoidal`, whose tensorator is the relative cup product,
  `pushPairing_eq_μ`);
* `theta_eq_mate_moduleCompIso`: this mate is `θ_□` of `pullPushData` (GL26 Lemma-Definition 7.13);
* `mate_comparison_tensor`: the resulting identity of morphisms, componentwise.

Everything is on `D(𝒪)`; `θ_□` of `D_qc` (`lemma_2_13`) is componentwise the same
(`PullPseudofunctor.Restriction.theta_app_hom`), as are the monoidal structures
(`pullQcMonoidal`, `liftMonoidal_μ_hom`).

## Inputs

* `PullTensorCompInput` (this directory): Stacks 07A4 is compatible with the compositors of 0D6D;
  AxiomMath's `smallEtaleDerivedPullbackTensorIso_comp`.
* `Mates.PullTensorAssocInput` (for `pullMonoidal`), `BaseChange.CompIsoAgreeInput` (two
  spellings of 0D6D).

## Non-vacuity

The hypotheses are statements of AxiomMath theorems and a commutative square of algebraic spaces;
the identity square is one.
-/

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.MonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Space Functor.LaxMonoidal Functor.OplaxMonoidal

namespace RelativeFM.Spaces.BaseChangeAdjoints

open RelativeFM.Spaces.Mates RelativeFM.Spaces.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable (hassoc : PullTensorAssocInput B S hS) (hcomp : PullTensorCompInput B S hS)

include hcomp in
/-- **The composition isomorphism of derived pullback is monoidal** (GL26 Lemma 2.13,
`lem:spacey_Lipman_Hashimoto`, monoidal part: `d_{f,g}` is a monoidal natural isomorphism): for
`f : X ⟶ Y`, `g : Y ⟶ Z`, the compositor `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` of Stacks 0D6D
(`BaseChange.moduleCompIso`) is a monoidal natural transformation for the monoidal structures
`pullMonoidal` (Stacks 07A4).  The compatibility with `δ` is `PullTensorCompInput`; the one with
the units follows (`isMonoidal_of_δ`). -/
theorem isMonoidal_moduleCompIso_hom {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) :
    letI := monoidalD X; letI := monoidalD Y; letI := monoidalD Z
    letI := pullMonoidal hassoc f; letI := pullMonoidal hassoc g
    letI := pullMonoidal hassoc (f ≫ g)
    NatTrans.IsMonoidal (moduleCompIso f g).hom := by
  let := monoidalD X; let := monoidalD Y; let := monoidalD Z
  let := pullMonoidal hassoc f; let := pullMonoidal hassoc g
  let := pullMonoidal hassoc (f ≫ g)
  refine isMonoidal_of_δ _ fun A A' => ?_
  have h := NatTrans.congr_app (hcomp f g) (A, A')
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app] at h
  rw [OplaxMonoidal.comp_δ, pullMonoidal_δ, pullMonoidal_δ, pullMonoidal_δ, Category.assoc]
  exact h

/-- The identification `Lk₁^* = Lk₂^*` along an equality `k₁ = k₂` is monoidal. -/
theorem isMonoidal_eqToHom_pull {X Y : AlgebraicSpaces B S hS} {k₁ k₂ : X ⟶ Y} (h : k₁ = k₂) :
    letI := monoidalD X; letI := monoidalD Y
    letI := pullMonoidal hassoc k₁; letI := pullMonoidal hassoc k₂
    NatTrans.IsMonoidal (eqToHom (congrArg (fun k => pull k) h)) := by
  subst h
  let := monoidalD X; let := monoidalD Y
  let := pullMonoidal hassoc k₁
  exact inferInstanceAs (NatTrans.IsMonoidal (𝟙 (pull k₁)))

variable {X' X Z' Z : AlgebraicSpaces B S hS} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'}
  {q' : X' ⟶ X}

include hcomp in
/-- **The base change map `θ_□` is monoidal**: for a commutative square `q' ≫ p = p' ≫ q`, the
mate `Lq^* Rp_* ⟶ Rp'_* L(q')^*` of `λ_□ : Lq^* ⋙ L(p')^* ≅ Lp^* ⋙ L(q')^*` (the composite of
compositors of Stacks 0D6D, as in `BaseChange.mate_lam_eq`) is a monoidal natural transformation,
for the monoidal structures `pullMonoidal` of the pullbacks and the lax monoidal structures
`Adjunction.rightAdjointLaxMonoidal` of `Rp_*`, `Rp'_*` (the relative cup products, Stacks 0B6C).
Doctrinal adjunction (`isMonoidal_mateEquiv`) applied to `λ_□`, which is monoidal by
`isMonoidal_moduleCompIso_hom`. -/
theorem isMonoidal_mate_comparison (w : q' ≫ p = p' ≫ q) :
    letI := monoidalD X; letI := monoidalD Z; letI := monoidalD X'; letI := monoidalD Z'
    letI := pullMonoidal hassoc p; letI := pullMonoidal hassoc q
    letI := pullMonoidal hassoc p'; letI := pullMonoidal hassoc q'
    letI := (pullPushAdj p).rightAdjointLaxMonoidal
    letI := (pullPushAdj p').rightAdjointLaxMonoidal
    NatTrans.IsMonoidal (mateEquiv (pullPushAdj p) (pullPushAdj p') ((moduleCompIso p' q).hom ≫
      (moduleCompIso q' p ≪≫ eqToIso (congrArg (fun f ↦ pull f) w)).inv)) := by
  let := monoidalD X; let := monoidalD Z; let := monoidalD X'; let := monoidalD Z'
  let := pullMonoidal hassoc p; let := pullMonoidal hassoc q
  let := pullMonoidal hassoc p'; let := pullMonoidal hassoc q'
  let := pullMonoidal hassoc (q' ≫ p); let := pullMonoidal hassoc (p' ≫ q)
  have := isMonoidal_moduleCompIso_hom hassoc hcomp p' q
  have := isMonoidal_moduleCompIso_hom hassoc hcomp q' p
  have := isMonoidal_eqToHom_pull hassoc w
  have : NatTrans.IsMonoidal (moduleCompIso q' p ≪≫ eqToIso (congrArg (fun f ↦ pull f) w)).hom :=
    inferInstanceAs (NatTrans.IsMonoidal ((moduleCompIso q' p).hom ≫ eqToHom _))
  exact isMonoidal_mateEquiv _ _ _

variable (hA : CompIsoAgreeInput B S hS)

include hA in
/-- `θ_□` of `pullPushData` (GL26 Lemma-Definition 7.13) is the mate of the comparison of
`isMonoidal_mate_comparison` (Stacks 0D6D's two spellings agree, `CompIsoAgreeInput`). -/
theorem theta_eq_mate_moduleCompIso (sq : CommSq p' q' q p) :
    (pullPushData B S hS).theta sq =
      mateEquiv (pullPushAdj p) (pullPushAdj p') ((moduleCompIso p' q).hom ≫
        (moduleCompIso q' p ≪≫ eqToIso (congrArg (fun f ↦ pull f) sq.w.symm)).inv) :=
  (theta_eq_mate sq).trans (mate_lam_eq hA sq sq.w.symm)

include hcomp in
/-- **Stacks 0H9A, the cup product part**: the base change map `θ_□` is compatible with the
relative cup products: for `A, A' ∈ D(𝒪_X)`,
`Lq^*(Rp_*A ⊗ Rp_*A') ⟶ Lq^*Rp_*(A ⊗ A') ⟶ Rp'_*L(q')^*(A ⊗ A')` equals
`Lq^*Rp_*A ⊗ Lq^*Rp_*A' ⟶ Rp'_*L(q')^*A ⊗ Rp'_*L(q')^*A' ⟶ Rp'_*(L(q')^*A ⊗ L(q')^*A')
⟶ Rp'_*L(q')^*(A ⊗ A')` after `Lq^*(Rp_*A ⊗ Rp_*A') ≅ Lq^*Rp_*A ⊗ Lq^*Rp_*A'`.  The tensor clause
of `isMonoidal_mate_comparison`. -/
theorem mate_comparison_tensor (w : q' ≫ p = p' ≫ q) (A A' : D B S hS X) :
    letI := monoidalD X; letI := monoidalD Z; letI := monoidalD X'; letI := monoidalD Z'
    letI := pullMonoidal hassoc p; letI := pullMonoidal hassoc q
    letI := pullMonoidal hassoc p'; letI := pullMonoidal hassoc q'
    letI := (pullPushAdj p).rightAdjointLaxMonoidal
    letI := (pullPushAdj p').rightAdjointLaxMonoidal
    μ (pull q) ((push p).obj A) ((push p).obj A') ≫ (pull q).map (μ (push p) A A') ≫
        (mateEquiv (pullPushAdj p) (pullPushAdj p') ((moduleCompIso p' q).hom ≫
          (moduleCompIso q' p ≪≫ eqToIso (congrArg (fun f ↦ pull f) w)).inv)).app (A ⊗ A') =
      ((mateEquiv (pullPushAdj p) (pullPushAdj p') ((moduleCompIso p' q).hom ≫
          (moduleCompIso q' p ≪≫ eqToIso (congrArg (fun f ↦ pull f) w)).inv)).app A ⊗ₘ
        (mateEquiv (pullPushAdj p) (pullPushAdj p') ((moduleCompIso p' q).hom ≫
          (moduleCompIso q' p ≪≫ eqToIso (congrArg (fun f ↦ pull f) w)).inv)).app A') ≫
        μ (push p') ((pull q').obj A) ((pull q').obj A') ≫ (push p').map (μ (pull q') A A') := by
  let := monoidalD X; let := monoidalD Z; let := monoidalD X'; let := monoidalD Z'
  let := pullMonoidal hassoc p; let := pullMonoidal hassoc q
  let := pullMonoidal hassoc p'; let := pullMonoidal hassoc q'
  let := (pullPushAdj p).rightAdjointLaxMonoidal
  let := (pullPushAdj p').rightAdjointLaxMonoidal
  have h := (isMonoidal_mate_comparison hassoc hcomp w).tensor A A'
  simpa only [LaxMonoidal.comp_μ, Category.assoc] using h

end RelativeFM.Spaces.BaseChangeAdjoints
