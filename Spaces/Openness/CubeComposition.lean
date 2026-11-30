/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.Openness.IsoTransport
import Spaces.Statements.Notions
import Spaces.Properness.Lemma57

/-!
# Iterated base change of an integral transform

Used in GL26 §12 (`sec:loci`), over algebraic spaces: "pseudofunctoriality of derived pullback
identifies the resulting fibre kernel with the corresponding fibre of `E`" (proofs of Lemma 12.2,
`lem:independence_for_rep_with_ff_or_eq`, Corollary 12.4, `cor:deform`, and Theorem 12.9,
`thm:fm_locus_weak_approx`).

In Setup 2.20 (`f_i : Y_i ⟶ S'`, `t : T ⟶ S'`) let `s : U ⟶ T`.  Base changing first along `t`
and then along `s` gives the cube over `U` of `Y_i ×_{S'} T ⟶ T` and the kernel
`L(s')^*L(t')^*K`; base changing along `s ≫ t` gives the cube over `U` of `Y_i ⟶ S'` and the
kernel `L((s ≫ t)')^*K`.

* `cubeIso`, `cubeMap_comp`, `baseChangeKernelCompIso`: the two cubes are identified by
  `(Y_i ×_{S'} T) ×_T U ≅ Y_i ×_{S'} U` (Mathlib's `pullbackLeftPullbackSndIso`) and the induced
  isomorphism `ψ` of the top vertices, and `L(s')^*L(t')^*K ≅ Lψ^*L((s ≫ t)')^*K`.
* `fFOrEquivOn_fibreTransform_comp_iff`: `Φ_{L(s')^*L(t')^*K}` restricts to a fully faithful
  functor (resp. an equivalence) on a family of subcategories stable under isomorphisms and under
  pullback along isomorphisms iff `Φ_{L((s ≫ t)')^*K}` does;
  `fFOrEquivOn_dqc_fibreTransform_comp_iff`, `fFOrEquivOn_dbCoh_fibreTransform_comp_iff`: for
  `D_qc` and for `D^b_coh`.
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
  {S' Y₁ Y₂ T U : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S') (s : U ⟶ T)

/-- The top vertices of the iterated cube and of the cube of the composite are isomorphic:
`((Y₁ ×_{S'} T) ×_T U) ×_U ((Y₂ ×_{S'} T) ×_T U) ≅ (Y₁ ×_{S'} U) ×_U (Y₂ ×_{S'} U)`. -/
def cubeIso :
    pullback (pullback.snd (pullback.snd f₁ t) s) (pullback.snd (pullback.snd f₂ t) s) ≅
      pullback (pullback.snd f₁ (s ≫ t)) (pullback.snd f₂ (s ≫ t)) :=
  asIso (pullback.map _ _ _ _ (pullbackLeftPullbackSndIso f₁ t s).hom
    (pullbackLeftPullbackSndIso f₂ t s).hom (𝟙 U) (by simp) (by simp))

@[reassoc (attr := simp)]
theorem cubeIso_hom_fst :
    (cubeIso f₁ f₂ t s).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (pullbackLeftPullbackSndIso f₁ t s).hom := by
  simp [cubeIso]

@[reassoc (attr := simp)]
theorem cubeIso_hom_snd :
    (cubeIso f₁ f₂ t s).hom ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ (pullbackLeftPullbackSndIso f₂ t s).hom := by
  simp [cubeIso]

/-- The cube maps of an iterated base change compose to the cube map of the composite. -/
theorem cubeMap_comp :
    cubeMap (pullback.snd f₁ t) (pullback.snd f₂ t) s ≫ cubeMap f₁ f₂ t =
      (cubeIso f₁ f₂ t s).hom ≫ cubeMap f₁ f₂ (s ≫ t) := by
  apply pullback.hom_ext <;> simp [cubeMap]

/-- `L(s')^*L(t')^*K ≅ Lψ^*L((s ≫ t)')^*K`, `ψ = cubeIso` (Stacks 0D6D). -/
def baseChangeKernelCompIso (K : D B S hS (pullback f₁ f₂)) :
    baseChangeKernel (pullback.snd f₁ t) (pullback.snd f₂ t) s (baseChangeKernel f₁ f₂ t K) ≅
      (pull (cubeIso f₁ f₂ t s).hom).obj (baseChangeKernel f₁ f₂ (s ≫ t) K) :=
  ((BaseChange.pullComp B S hS _ _).app K).symm ≪≫
    eqToIso (by rw [cubeMap_comp]) ≪≫ (BaseChange.pullComp B S hS _ _).app K

/-- **Iterated base change of an integral transform**: for a family `P` of full subcategories of
the `D(𝒪_X)` stable under isomorphisms and under `Le^*` for isomorphisms `e`, the fibre transform
`Φ_{L(s')^*L(t')^*K}` of the base change along `t` and then `s` restricts to a fully faithful
functor (resp. an equivalence) on `P` iff the fibre transform `Φ_{L((s ≫ t)')^*K}` does. -/
theorem fFOrEquivOn_fibreTransform_comp_iff (equiv : Bool)
    (P : ∀ X : AlgebraicSpaces B S hS, ObjectProperty (D B S hS X))
    (hPiso : ∀ X, (P X).IsClosedUnderIsomorphisms)
    (hP : ∀ {X Y : AlgebraicSpaces B S hS} (e : X ≅ Y) (E : D B S hS Y), P Y E →
      P X ((pull e.hom).obj E))
    (K : D B S hS (pullback f₁ f₂)) :
    FFOrEquivOn equiv (P _) (P _)
        (fibreTransform (pullback.snd f₁ t) (pullback.snd f₂ t) s (baseChangeKernel f₁ f₂ t K)) ↔
      FFOrEquivOn equiv (P _) (P _) (fibreTransform f₁ f₂ (s ≫ t) K) :=
  fFOrEquivOn_spanTransform_iff equiv P hPiso hP _ _ _ _ _ _
    (pullbackLeftPullbackSndIso f₁ t s) (pullbackLeftPullbackSndIso f₂ t s) (cubeIso f₁ f₂ t s)
    (cubeIso_hom_fst f₁ f₂ t s).symm (cubeIso_hom_snd f₁ f₂ t s).symm
    (baseChangeKernelCompIso f₁ f₂ t s K)

/-- **Iterated base change, on `D_qc`** (`fFOrEquivOn_fibreTransform_comp_iff`; Stacks 08F4). -/
theorem fFOrEquivOn_dqc_fibreTransform_comp_iff (h08F4 : Tag08F4Input B S hS) (equiv : Bool)
    (K : D B S hS (pullback f₁ f₂)) :
    FFOrEquivOn equiv (Dqc _) (Dqc _)
        (fibreTransform (pullback.snd f₁ t) (pullback.snd f₂ t) s (baseChangeKernel f₁ f₂ t K)) ↔
      FFOrEquivOn equiv (Dqc _) (Dqc _) (fibreTransform f₁ f₂ (s ≫ t) K) :=
  fFOrEquivOn_fibreTransform_comp_iff f₁ f₂ t s equiv (fun X => Dqc X)
    (fun X => Supported.isClosedUnderIsomorphisms_qcohDerived X)
    (fun e E hE => h08F4 e.hom E hE) K

/-- **Iterated base change, on `D^b_coh`** (`fFOrEquivOn_fibreTransform_comp_iff`; an
isomorphism is flat, Stacks 08H4). -/
theorem fFOrEquivOn_dbCoh_fibreTransform_comp_iff (h08F4 : Tag08F4Input B S hS)
    (hex : Conservative.FlatPullbackExactInput B S hS)
    (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS) (equiv : Bool)
    (K : D B S hS (pullback f₁ f₂)) :
    FFOrEquivOn equiv (DbCoh _) (DbCoh _)
        (fibreTransform (pullback.snd f₁ t) (pullback.snd f₂ t) s (baseChangeKernel f₁ f₂ t K)) ↔
      FFOrEquivOn equiv (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ (s ≫ t) K) :=
  fFOrEquivOn_fibreTransform_comp_iff f₁ f₂ t s equiv (fun X => DbCoh X)
    (fun _ => ⟨fun e h =>
      ⟨Perfectness.dbqc_of_iso e h.1, Properness.isPseudoCoherent_of_iso e h.2⟩⟩)
    (fun e _ hE => dbCoh_pull_iso e h08F4 hex h08H4 hE) K

/-- The fibre transform only depends on the morphism `t` through its value. -/
theorem fFOrEquivOn_fibreTransform_congr {t t' : T ⟶ S'} (h : t = t') (equiv : Bool)
    (P : ∀ X : AlgebraicSpaces B S hS, ObjectProperty (D B S hS X))
    (K : D B S hS (pullback f₁ f₂)) :
    FFOrEquivOn equiv (P _) (P _) (fibreTransform f₁ f₂ t K) ↔
      FFOrEquivOn equiv (P _) (P _) (fibreTransform f₁ f₂ t' K) := by
  subst h
  rfl

end RelativeFM.Spaces.Openness
