/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.Openness.CubeComposition
import Spaces.Points.Residual
import Spaces.Statements.Main

/-!
# GL26 Corollary 12.4: the loci `fm`, `FM` commute with base change

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §12.1
(`sec:loci_rel_perf`), over algebraic spaces.

**Corollary 12.4** (`cor:deform`): in Setup 2.20 (`setup:fm_cube_pullback`), let
`K ∈ D_qc(Y₁ ×_S Y₂)` be pseudocoherent and relatively perfect over each `Y_i`.  Then
`t⁻¹(fm(K)) = fm(L(t')^*K)` and `t⁻¹(FM(K)) = FM(L(t')^*K)`.

## What is proved

* `corollary_12_4_of : Statements.corollary_12_4Statement B S hS`, the statement of
  `Spaces/Statements/Main.lean`, from Lemma 12.2 (`Statements.lemma_12_2Statement`, a premise:
  `Openness.lemma_12_2_of`).
* `fmLocus_baseChangeKernel_subset`, `FMLocus_baseChangeKernel_subset`:
  `fm(L(t')^*K) ⊆ t⁻¹(fm(K))`, `FM(L(t')^*K) ⊆ t⁻¹(FM(K))` for every `K` and every `t`, with no
  hypothesis.
* `mem_locus_baseChangeKernel_iff`: for a representative `z : Spec k ⟶ T`, the fibre transform of
  `L(t')^*K` at `z` is fully faithful (an equivalence) on `D_qc` iff that of `K` at
  `t ∘ z : Spec k ⟶ S'` is.

## Proof, and the difference from GL26's

A representative `z : Spec k ⟶ T` of `q` gives the representative `t ∘ z` of `t(q)`
(`Points.ofHom`), and the fibre transform of `L(t')^*K` at `z` is identified with that of `K` at
`t ∘ z` (`fFOrEquivOn_dqc_fibreTransform_comp_iff`; GL26: "pseudofunctoriality").  So
`q ∈ fm(L(t')^*K)` implies `t(q) ∈ fm(K)`; conversely, if `t(q) ∈ fm(K)` then full faithfulness
holds at the representative `t ∘ z` of `t(q)` by Lemma 12.2, hence `q ∈ fm(L(t')^*K)`.

Deviation (proof): GL26 argues with the residue fields `κ(q) ⟶ κ(t(q))` (Stacks 0EMV),
Theorem 10.13 (`thm:descent_ascent`) and Proposition 10.11 (`prop:descent`); here Lemma 12.2
(`lem:independence_for_rep_with_ff_or_eq`) for the representative `t ∘ z` of `t(q)` is used, and
the residue fields, Corollary 6.18 (`cor:noetherian_base_change_for_relative_perfectness`),
Theorem 10.13 and Proposition 10.11 are not used beyond their use in Lemma 12.2.

## Non-vacuity

`Spaces/Openness/NonVacuity.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Openness

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The composite of a representative `z : Spec k ⟶ T` with `t : T ⟶ S'` represents `t([z])`
(GL26 Lemma 2.8, `lem:factor_residual_gerbes`). -/
theorem point_ofHom_comp {T S' : AlgebraicSpaces B S hS} (z : Representative T) (t : T ⟶ S') :
    (Points.ofHom (z.hom ≫ t)).point = ptsMap t z.point := by
  have h := Points.ptsMap_tautological (z.hom ≫ t)
  have h' : ptsMap (z.hom ≫ t) (Points.tautological hS z.contained z.toBase).point =
      ptsMap t (ptsMap z.hom (Points.tautological hS z.contained z.toBase).point) := by
    simp only [ptsMap, ObjectProperty.FullSubcategory.comp_hom, pointsMap_comp,
      Function.comp_apply]
  have h₂ : ptsMap z.hom (Points.tautological hS z.contained z.toBase).point = z.point :=
    (Points.ptsMap_tautological z.hom).trans
      (congrArg (fun r : Representative T => r.point) (Points.ofHom_hom z))
  exact h.symm.trans (h'.trans (congrArg (ptsMap t) h₂))

section Corollary

variable (h08F4 : Tag08F4Input B S hS) {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
  (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

include h08F4 in
/-- **The fibre of `L(t')^*K` at `z` is the fibre of `K` at `t ∘ z`**: for a representative
`z : Spec k ⟶ T`, the fibre transform of `L(t')^*K` at `z` is fully faithful (resp. an
equivalence) on `D_qc` iff the fibre transform of `K` at the representative `t ∘ z` of `t([z])`
is. -/
theorem mem_locus_baseChangeKernel_iff (equiv : Bool) (K : D B S hS (pullback f₁ f₂))
    (z : Representative T) :
    FFOrEquivOn equiv (Dqc _) (Dqc _)
        (fibreTransform (pullback.snd f₁ t) (pullback.snd f₂ t) z.hom
          (baseChangeKernel f₁ f₂ t K)) ↔
      FFOrEquivOn equiv (Dqc _) (Dqc _)
        (fibreTransform f₁ f₂ (Points.ofHom (z.hom ≫ t)).hom K) :=
  (fFOrEquivOn_dqc_fibreTransform_comp_iff f₁ f₂ t z.hom h08F4 equiv K).trans
    (fFOrEquivOn_fibreTransform_congr f₁ f₂ (Points.hom_ofHom (z.hom ≫ t)).symm equiv
      (fun X => Dqc X) K)

include h08F4 in
/-- `fm(L(t')^*K) ⊆ t⁻¹(fm(K))`, for every kernel `K` and every `t : T ⟶ S'`. -/
theorem fmLocus_baseChangeKernel_subset (K : D B S hS (pullback f₁ f₂)) :
    fmLocus (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K) ⊆
      ptsMap t ⁻¹' fmLocus f₁ f₂ K := by
  rintro q ⟨z, rfl, hz⟩
  exact ⟨Points.ofHom (z.hom ≫ t), point_ofHom_comp z t,
    (mem_locus_baseChangeKernel_iff h08F4 f₁ f₂ t false K z).1 hz⟩

include h08F4 in
/-- `FM(L(t')^*K) ⊆ t⁻¹(FM(K))`, for every kernel `K` and every `t : T ⟶ S'`. -/
theorem FMLocus_baseChangeKernel_subset (K : D B S hS (pullback f₁ f₂)) :
    FMLocus (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K) ⊆
      ptsMap t ⁻¹' FMLocus f₁ f₂ K := by
  rintro q ⟨z, rfl, hz⟩
  exact ⟨Points.ofHom (z.hom ≫ t), point_ofHom_comp z t,
    (mem_locus_baseChangeKernel_iff h08F4 f₁ f₂ t true K z).1 hz⟩

end Corollary

/-- **Corollary 12.4** (`cor:deform`), as stated in `Spaces/Statements/Main.lean`, from Lemma 12.2
(`h122 : Statements.lemma_12_2Statement`): in Setup 2.20, for `K ∈ D_qc(Y₁ ×_{S'} Y₂)`
pseudo-coherent and relatively perfect over each `Y_i`, `|t|⁻¹(fm(K)) = fm(L(t')^*K)` and
`|t|⁻¹(FM(K)) = FM(L(t')^*K)`. -/
theorem corollary_12_4_of (h08F4 : Tag08F4Input B S hS) (h122 : lemma_12_2Statement B S hS) :
    corollary_12_4Statement B S hS := by
  intro hZ S' Y₁ Y₂ T f₁ f₂ t hS' _ hf₁ hfl₁ hf₂ hfl₂ K hKq hKpc h1 h2
  have key : ∀ (equiv : Bool) (q : Pts T),
      (∃ x : Representative S', x.Represents (ptsMap t q) ∧
        FFOrEquivOn equiv (Dqc _) (Dqc _) (fibreTransform f₁ f₂ x.hom K)) →
      ∃ z : Representative T, z.Represents q ∧
        FFOrEquivOn equiv (Dqc _) (Dqc _)
          (fibreTransform (pullback.snd f₁ t) (pullback.snd f₂ t) z.hom
            (baseChangeKernel f₁ f₂ t K)) := by
    rintro equiv q ⟨x, hx, hxK⟩
    obtain ⟨z, hz⟩ : ∃ z : Representative T, z.Represents q := Quot.exists_rep q
    refine ⟨z, hz, (mem_locus_baseChangeKernel_iff h08F4 f₁ f₂ t equiv K z).2 ?_⟩
    exact (h122 hZ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hKq hKpc h1 h2 equiv x
      (Points.ofHom (z.hom ≫ t))
      (hx.trans ((congrArg (ptsMap t) hz).symm.trans (point_ofHom_comp z t).symm))).1 hxK
  exact ⟨Set.Subset.antisymm (fun q hq => key false q hq)
      (fmLocus_baseChangeKernel_subset h08F4 f₁ f₂ t K),
    Set.Subset.antisymm (fun q hq => key true q hq)
      (FMLocus_baseChangeKernel_subset h08F4 f₁ f₂ t K)⟩

end RelativeFM.Spaces.Openness
