/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.Openness.CubeComposition
import Spaces.Openness.Proposition1011Statement
import Spaces.Dbcoh.Theorem616
import Spaces.Points.Residual
import Spaces.Statements.Main
import StacksFrontier.AlgebraicGeometry.Spaces.FlatFieldCover
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Cancellation

/-!
# GL26 Lemma 12.2: full faithfulness at a point does not depend on the representative

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §12.1
(`sec:loci_rel_perf`), over algebraic spaces.

**Lemma 12.2** (`lem:independence_for_rep_with_ff_or_eq`): in Setup 2.20
(`setup:fm_cube_pullback`), let `K ∈ D_qc(Y₁ ×_S Y₂)` be pseudocoherent and relatively perfect
over each `Y_i`.  The condition that `Φ_K` is fully faithful (resp. an equivalence) at some
`p ∈ |S|` is independent of the representative of `p`.

## What is proved

* `lemma_12_2_of : Statements.lemma_12_2Statement B S hS`, the statement of
  `Spaces/Statements/Main.lean`, from Proposition 10.11 (1)
  (`DescentAscent.Proposition1011OneStatement`, a premise) and Corollary 9.4
  (`BaseChangeAdjoints.Corollary94Statement`, a premise used only for "an equivalence").
* `lemma_12_2_fullyFaithful`: the fully faithful case, without Corollary 9.4.
* `fFOrEquivOn_fibreTransform_of_point_eq`: the implication for two representatives.
* `exists_common_representative`: two representatives of one point are dominated by a third
  (Stacks 03BT); `isQuasiAffineHom_fieldMap`, `isFlatHom_fieldMap`, `isSurjective_fieldMap`: a
  morphism `Spec ℓ ⟶ Spec k` of field spectra is quasi-affine (Lemma 2.19) and faithfully flat.

## Proof (GL26's)

Let `t : Spec k ⟶ S`, `h : Spec k' ⟶ S` represent `p`, with `Φ_{L(t')^*K}` fully faithful (an
equivalence) on `D_qc`, and let `b : Spec ℓ ⟶ Spec k`, `a : Spec ℓ ⟶ Spec k'` with
`t ∘ b = h ∘ a`.

1. Ascent along `b` for the family `Y_i ×_S Spec k ⟶ Spec k` and the kernel `L(t')^*K`
   (`DescentAscent.ascent_dqc`, the `D_qc` form of Proposition 10.12, `prop:ascending`).
2. The fibre transform of the base change along `t` and then `b` is identified with that along
   `t ∘ b = h ∘ a`, and with that along `h` and then `a`
   (`fFOrEquivOn_dqc_fibreTransform_comp_iff`; "e.g. use that `h ∘ a = t ∘ b`" in GL26).
3. Descent along `a` for the family `Y_i ×_S Spec k' ⟶ Spec k'` and the kernel `L(h')^*K`, which
   is pseudo-coherent and relatively perfect over each factor (Theorem 6.16, (1) ⇒ (2)):
   Lemma 10.9 (`lem:equivalences_induced`) over `Spec ℓ` (`D_qc` ⇒ `D^b_coh`), Proposition 10.11
   (1) (`prop:descent`), and Lemma 10.9 over `Spec k'` (`D^b_coh` ⇒ `D_qc`).

For equivalences GL26 argues with the kernel `K'` of the right adjoint; with Proposition 10.11
stated for both cases this is the same argument as for full faithfulness, Lemma 10.9 over
`Spec ℓ` for equivalences being where Corollary 9.4 enters.

## Premises

`DescentAscent.Proposition1011OneStatement` (Proposition 10.11 (1));
`BaseChangeAdjoints.Corollary94Statement` (equivalences only); `h312`, `h44`, `h32` (GL26
Proposition 3.12, Lemma 4.4, Lemma 3.2, proved in `SpacesVerified`); the tagged AxiomMath inputs
of `Spaces/DescentAscent/Proposition1012.lean`, `Conservative.QuasiAffineCompInput` and
`Supported.AffineQuasiSeparatedInput`.

## Non-vacuity

`Spaces/Openness/NonVacuity.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Openness

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.BaseChange
  RelativeFM.Spaces.Dbcoh RelativeFM.Spaces.DescentAscent

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Representatives of one point -/

section Representatives

variable {X : AlgebraicSpaces B S hS}

/-- The morphism `Spec ℓ ⟶ Spec k` of algebraic spaces given by a morphism of the site between
the objects of two representatives. -/
abbrev fieldMap {x r : Representative X}
    (a : r.siteObject B S hS X.1 ⟶ x.siteObject B S hS X.1) : r.space ⟶ x.space :=
  ObjectProperty.homMk (yoneda.map a)

/-- **Two representatives of one point are dominated by a third** (Stacks 03BT): if
`t : Spec k ⟶ X` and `h : Spec k' ⟶ X` represent the same point, there are a field `ℓ` and
`b : Spec ℓ ⟶ Spec k`, `a : Spec ℓ ⟶ Spec k'` with `t ∘ b = h ∘ a`. -/
theorem exists_common_representative (x y : Representative X) (h : x.point = y.point) :
    ∃ (r : Representative X) (a : r.siteObject B S hS X.1 ⟶ x.siteObject B S hS X.1)
      (b : r.siteObject B S hS X.1 ⟶ y.siteObject B S hS X.1),
      fieldMap a ≫ x.hom = r.hom ∧ fieldMap b ≫ y.hom = r.hom := by
  obtain ⟨r, ⟨a, ha⟩, ⟨b, hb⟩⟩ := (FieldValuedPoint.class_eq_class_iff B S hS X.1 x y).1 h
  refine ⟨r, a, b, ObjectProperty.hom_ext _ ?_, ObjectProperty.hom_ext _ ?_⟩
  · change yoneda.map a ≫ yonedaEquiv.symm x.value = yonedaEquiv.symm r.value
    rw [← ha]
    exact (yonedaEquiv_symm_map a.op x.value).symm
  · change yoneda.map b ≫ yonedaEquiv.symm y.value = yonedaEquiv.symm r.value
    rw [← hb]
    exact (yonedaEquiv_symm_map b.op y.value).symm

variable (hZ : B.Contains (⊤_ Scheme.{u}))

/-- A morphism `Spec ℓ ⟶ Spec k` of field spectra is quasi-affine (GL26 Lemma 2.19,
`lem:quasi_affine_diagonal`). -/
theorem isQuasiAffineHom_fieldMap (hcomp : Conservative.QuasiAffineCompInput B (⊤_ Scheme.{u}) hZ)
    (hqs : Supported.AffineQuasiSeparatedInput B S hS) {x r : Representative X}
    (a : r.siteObject B S hS X.1 ⟶ x.siteObject B S hS X.1) : IsQuasiAffineHom (fieldMap a) :=
  Points.lemma_2_19 hZ hcomp (isNoetherianSpace_space hqs hZ x).2.1 (r.siteObject B S hS X.1)
    (inferInstanceAs (Scheme.IsQuasiAffine (Spec (.of r.carrier)))) (fieldMap a)

/-- A morphism `Spec ℓ ⟶ Spec k` of field spectra is flat (every module over a field is
flat). -/
theorem isFlatHom_fieldMap {x r : Representative X}
    (a : r.siteObject B S hS X.1 ⟶ x.siteObject B S hS X.1) : IsFlatHom (fieldMap a) :=
  isFlat_yoneda_map B S hS a
    (flat_of_isField_stalk _ fun _ => isField_stalk_Spec_field x.carrier _)

/-- A morphism `Spec ℓ ⟶ Spec k` of field spectra is surjective on points. -/
theorem isSurjective_fieldMap {x r : Representative X}
    (a : r.siteObject B S hS X.1 ⟶ x.siteObject B S hS X.1) :
    IsSurjective B S hS (fieldMap a).hom :=
  Points.ptsMap_fieldSpace_surjective (fieldMap a)

end Representatives

/-! ### Lemma 12.2 -/

section Lemma

variable (h06 : Tag06UQInput B S hS) (h08F3 : Supported.Tag08F3Input B S hS)
  (h09M8 : LP26.Tag09M8Input B S hS) (hsuppT : Supported.SupportTriangulatedInput B S hS)
  (h0AEC : Supported.Tag0AECInput B S hS) (h0AED : Supported.Tag0AEDInput B S hS)
  (h0E55 : Duality.Tag0E55Input B S hS)
  (h0CR4 : Tag0CR4Input B S hS) (h08G8 : LP26.PerfectPseudoCoherentInput B S hS)
  (h312 : Properness.Proposition312_3_1Statement (B := B) (S := S) (hS := hS))
  (h4 : Tag08F4Input B S hS) (h5 : Tag08F5Input B S hS)
  (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
  (h08IK : LP26.Tag08IKInput B S hS) (h08IKp : Properness.Tag08IKInput B S hS)
  (hPq : LP26.PerfectQcohInput B S hS)
  (h08HP : LP26.Tag08HPInput B S hS) (h08FU : LP26.Tag08FU2Input B S hS)
  (h073B : LP26.Tag073BInput B S hS) (hqcs : LP26.OpenSubspaceQuasiCompactInput B S hS)
  (hiso : LP26.CoherentOfIsoInput B S hS) (hle : TensorIsLEInput B S hS)
  (hpt : Properness.PerfectTensorPseudoCoherentInput B S hS) (hN : ProperNoetherianInput B S hS)
  (h08GK : Properness.Tag08GKInput B S hS) (hps : Properness.ProperFiniteTypeSupportInput B S hS)
  (hft : Properness.CoherentFiniteTypeInput B S hS)
  (hFA : Tag08FAInput B S hS) (h08FAb : LP26.Tag08FABoundInput B S hS)
  (hIN : Tag08INInput B S hS) (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
  (hLE : Perfectness.AffinePushforwardLEInput B S hS) (hGE : Perfectness.PushforwardGEInput B S hS)
  (hGEt : Perfectness.PerfectTensorGEInput B S hS) (hLEt : Perfectness.PerfectTensorLEInput B S hS)
  (hpp : LP26.PerfectPullbackInput B S hS)
  (hF : FlatBaseChangeInput B S hS) (hA : CompIsoAgreeInput B S hS)
  (h08IR : Mates.Tag08IRInput B S hS) (hTF : Mates.TorIndependentOfFlatInput B S hS)
  (hTS : Mates.TorIndependentSymmInput B S hS) (h073B2 : LP26.Tag073BTwoInput B S hS)
  (hsrc : LP26.QuasiCompactSourceInput B S hS)
  (h32 : Conservative.Lemma32Statement B S hS) (h44 : ∀ hZ, RelPerfect.Lemma44Statement B S hS hZ)
  (hqs : Supported.AffineQuasiSeparatedInput B S hS)
  (h1011 : Proposition1011OneStatement B S hS)
  (hZ : B.Contains (⊤_ Scheme.{u}))
  (hcomp : Conservative.QuasiAffineCompInput B (⊤_ Scheme.{u}) hZ)
  {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

include h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4 h08G8 h312 h4 h5 h08H4 h08IK h08IKp hPq
  h08HP h08FU h073B hqcs hiso hle hpt hN h08GK hps hft hFA h08FAb hIN hO hLE hGE hGEt hLEt hpp hF hA
  h08IR hTF hTS h073B2 hsrc h32 h44 hqs h1011 hcomp in
/-- **Lemma 12.2, one implication** (`lem:independence_for_rep_with_ff_or_eq`): in Setup 2.20
let `K ∈ D_qc(Y₁ ×_{S'} Y₂)` be pseudo-coherent and relatively perfect over each `Y_i`, and let
`x`, `y` be representatives of one point of `|S'|`.  If the fibre transform at `x` is fully
faithful (resp. an equivalence) on `D_qc`, so is the fibre transform at `y`.  Corollary 9.4
(`h94`) is used only for "an equivalence". -/
theorem fFOrEquivOn_fibreTransform_of_point_eq (hS' : IsNoetherianSpace hZ S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) (equiv : Bool)
    (h94 : equiv = true → BaseChangeAdjoints.Corollary94Statement B S hS)
    (x y : Representative S') (hxy : x.point = y.point)
    (h : FFOrEquivOn equiv (Dqc _) (Dqc _) (fibreTransform f₁ f₂ x.hom K)) :
    FFOrEquivOn equiv (Dqc _) (Dqc _) (fibreTransform f₁ f₂ y.hom K) := by
  obtain ⟨r, a, b, ha, hb⟩ := exists_common_representative x y hxy
  have hx := isNoetherianSpace_space hqs hZ x
  have hy := isNoetherianSpace_space hqs hZ y
  have hr := isNoetherianSpace_space hqs hZ r
  have hyqa := isQuasiAffineHom_hom hZ hcomp hS'.2.1 y
  have hbqa := isQuasiAffineHom_fieldMap hZ hcomp hqs b
  -- the families over `Spec k` (at `x`) and `Spec k'` (at `y`)
  have hflx₁ : IsFlatHom (pullback.snd f₁ x.hom) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ x.hom) hfl₁
  have hflx₂ : IsFlatHom (pullback.snd f₂ x.hom) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₂ x.hom) hfl₂
  have hfly₁ : IsFlatHom (pullback.snd f₁ y.hom) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ y.hom) hfl₁
  have hfly₂ : IsFlatHom (pullback.snd f₂ y.hom) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₂ y.hom) hfl₂
  -- 1. ascent along `Spec ℓ ⟶ Spec k`
  have h₁ : FFOrEquivOn equiv (Dqc _) (Dqc _)
      (fibreTransform (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom) (fieldMap a)
        (baseChangeKernel f₁ f₂ x.hom K)) := by
    have hasc := ascent_dqc h06 h0E55 h0CR4 h4 h5 h073B hN hFA hIN hF hA h08IR hTF hTS h073B2 h32
      hZ (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom) (fieldMap a) hx hr (isProperHom_snd hf₁)
      hflx₁ (isProperHom_snd hf₂) hflx₂ (isQuasiAffineHom_fieldMap hZ hcomp hqs a)
      (h4 (cubeMap f₁ f₂ x.hom) K hKq)
    cases equiv
    · exact hasc.1 h
    · exact hasc.2 h
  -- 2. `t ∘ b = h ∘ a`
  have h₂ : FFOrEquivOn equiv (Dqc _) (Dqc _) (fibreTransform f₁ f₂ r.hom K) :=
    (fFOrEquivOn_fibreTransform_congr f₁ f₂ ha equiv (fun X => Dqc X) K).1
      ((fFOrEquivOn_dqc_fibreTransform_comp_iff f₁ f₂ x.hom (fieldMap a) h4 equiv K).1 h₁)
  have h₃ : FFOrEquivOn equiv (Dqc _) (Dqc _)
      (fibreTransform (pullback.snd f₁ y.hom) (pullback.snd f₂ y.hom) (fieldMap b)
        (baseChangeKernel f₁ f₂ y.hom K)) :=
    (fFOrEquivOn_dqc_fibreTransform_comp_iff f₁ f₂ y.hom (fieldMap b) h4 equiv K).2
      ((fFOrEquivOn_fibreTransform_congr f₁ f₂ hb equiv (fun X => Dqc X) K).2 h₂)
  -- 3. descent along `Spec ℓ ⟶ Spec k'`: the kernels are relatively perfect
  have hKy₁ := isRelPerfOverFst_baseChangeKernel h4 h5 hFA h08FAb h08IR hIN hZ h073B h073B2 hsrc
    (h44 hZ) hTF hTS hN f₁ f₂ y.hom hS' hy hf₁ hf₂ hfl₂ hyqa h1
  have hKy₂ := isRelPerfOverSnd_baseChangeKernel h4 h5 hFA h08FAb h08IR hIN hZ h073B h073B2 hsrc
    (h44 hZ) hTF hTS hN f₁ f₂ y.hom hS' hy hf₁ hfl₁ hf₂ hyqa h2
  have hKyq : Dqc _ (baseChangeKernel f₁ f₂ y.hom K) := h4 (cubeMap f₁ f₂ y.hom) K hKq
  have hKypc : IsPseudoCoherent _ (baseChangeKernel f₁ f₂ y.hom K) :=
    h08H4 (cubeMap f₁ f₂ y.hom) K hKpc
  have hKb₁ := isRelPerfOverFst_baseChangeKernel h4 h5 hFA h08FAb h08IR hIN hZ h073B h073B2 hsrc
    (h44 hZ) hTF hTS hN (pullback.snd f₁ y.hom) (pullback.snd f₂ y.hom) (fieldMap b) hy hr
    (isProperHom_snd hf₁) (isProperHom_snd hf₂) hfly₂ hbqa hKy₁
  have hKb₂ := isRelPerfOverSnd_baseChangeKernel h4 h5 hFA h08FAb h08IR hIN hZ h073B h073B2 hsrc
    (h44 hZ) hTF hTS hN (pullback.snd f₁ y.hom) (pullback.snd f₂ y.hom) (fieldMap b) hy hr
    (isProperHom_snd hf₁) hfly₁ (isProperHom_snd hf₂) hbqa hKy₂
  have hYy₁ := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ y.hom) hy
    (isProperHom_snd hf₁)
  have hYy₂ := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₂ y.hom) hy
    (isProperHom_snd hf₂)
  have hYb₁ := isNoetherianSpace_of_isProperHom hN hZ
    (pullback.snd (pullback.snd f₁ y.hom) (fieldMap b)) hr (isProperHom_snd (isProperHom_snd hf₁))
  have hYb₂ := isNoetherianSpace_of_isProperHom hN hZ
    (pullback.snd (pullback.snd f₂ y.hom) (fieldMap b)) hr (isProperHom_snd (isProperHom_snd hf₂))
  -- Lemma 10.9 over `Spec ℓ` and over `Spec k'`
  have hLr := lemma_10_9_core h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4 h08G8 h312 h4 h5
    h08H4 h08IK h08IKp hPq h08HP h08FU h073B hqcs hiso hle hpt hN h08GK hps hft hFA h08FAb hIN hO
    hLE hGE hGEt hLEt hpp hZ (pullback.snd (pullback.snd f₁ y.hom) (fieldMap b))
    (pullback.snd (pullback.snd f₂ y.hom) (fieldMap b)) hr hYb₁ hYb₂
    (isProperHom_snd (isProperHom_snd hf₁))
    (Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback _ _) hfly₁)
    (isProperHom_snd (isProperHom_snd hf₂))
    (Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback _ _) hfly₂)
    (h4 (cubeMap _ _ (fieldMap b)) _ hKyq) (h08H4 (cubeMap _ _ (fieldMap b)) _ hKypc) hKb₁ hKb₂
  have hLy := lemma_10_9_core h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4 h08G8 h312 h4 h5
    h08H4 h08IK h08IKp hPq h08HP h08FU h073B hqcs hiso hle hpt hN h08GK hps hft hFA h08FAb hIN hO
    hLE hGE hGEt hLEt hpp hZ (pullback.snd f₁ y.hom) (pullback.snd f₂ y.hom) hy hYy₁ hYy₂
    (isProperHom_snd hf₁) hfly₁ (isProperHom_snd hf₂) hfly₂ hKyq hKypc hKy₁ hKy₂
  have h₄ : FFOrEquivOn equiv (DbCoh _) (DbCoh _)
      (fibreTransform (pullback.snd f₁ y.hom) (pullback.snd f₂ y.hom) (fieldMap b)
        (baseChangeKernel f₁ f₂ y.hom K)) := by
    cases equiv
    · exact (hLr.1.out 1 2).1 h₃
    · exact ((hLr.2.2 (h94 rfl)).out 1 2).1 h₃
  have h₅ := h1011 hZ (pullback.snd f₁ y.hom) (pullback.snd f₂ y.hom) (fieldMap b) hy hr
    (isProperHom_snd hf₁) hfly₁ (isProperHom_snd hf₂) hfly₂ hbqa (isFlatHom_fieldMap b)
    (isSurjective_fieldMap b) _ hKyq hKypc hKy₁ hKy₂ equiv h₄
  cases equiv
  · exact (hLy.1.out 1 2).2 h₅
  · exact hLy.2.1 h₅

include h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4 h08G8 h312 h4 h5 h08H4 h08IK h08IKp hPq
  h08HP h08FU h073B hqcs hiso hle hpt hN h08GK hps hft hFA h08FAb hIN hO hLE hGE hGEt hLEt hpp hF hA
  h08IR hTF hTS h073B2 hsrc h32 h44 hqs h1011 hcomp in
/-- **Lemma 12.2, fully faithful case** (`lem:independence_for_rep_with_ff_or_eq`): in Setup 2.20
let `K ∈ D_qc(Y₁ ×_{S'} Y₂)` be pseudo-coherent and relatively perfect over each `Y_i`.  For two
representatives `x`, `y` of one point of `|S'|`, the fibre transform at `x` is fully faithful on
`D_qc` iff the fibre transform at `y` is.  From Proposition 10.11 (1) (`h1011`). -/
theorem lemma_12_2_fullyFaithful (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K)
    (x y : Representative S') (hxy : x.point = y.point) :
    FullyFaithfulOn (Dqc _) (Dqc _) (fibreTransform f₁ f₂ x.hom K) ↔
      FullyFaithfulOn (Dqc _) (Dqc _) (fibreTransform f₁ f₂ y.hom K) :=
  ⟨fFOrEquivOn_fibreTransform_of_point_eq h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4 h08G8
      h312 h4 h5 h08H4 h08IK h08IKp hPq h08HP h08FU h073B hqcs hiso hle hpt hN h08GK hps hft hFA
      h08FAb hIN hO hLE hGE hGEt hLEt hpp hF hA h08IR hTF hTS h073B2 hsrc h32 h44 hqs h1011 hZ hcomp
      f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hKq hKpc h1 h2 false (fun h => absurd h (by decide)) x y hxy,
    fFOrEquivOn_fibreTransform_of_point_eq h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4 h08G8
      h312 h4 h5 h08H4 h08IK h08IKp hPq h08HP h08FU h073B hqcs hiso hle hpt hN h08GK hps hft hFA
      h08FAb hIN hO hLE hGE hGEt hLEt hpp hF hA h08IR hTF hTS h073B2 hsrc h32 h44 hqs h1011 hZ hcomp
      f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hKq hKpc h1 h2 false (fun h => absurd h (by decide)) y x
      hxy.symm⟩

end Lemma

section Statement

variable (h06 : Tag06UQInput B S hS) (h08F3 : Supported.Tag08F3Input B S hS)
  (h09M8 : LP26.Tag09M8Input B S hS) (hsuppT : Supported.SupportTriangulatedInput B S hS)
  (h0AEC : Supported.Tag0AECInput B S hS) (h0AED : Supported.Tag0AEDInput B S hS)
  (h0E55 : Duality.Tag0E55Input B S hS)
  (h0CR4 : Tag0CR4Input B S hS) (h08G8 : LP26.PerfectPseudoCoherentInput B S hS)
  (h312 : Properness.Proposition312_3_1Statement (B := B) (S := S) (hS := hS))
  (h4 : Tag08F4Input B S hS) (h5 : Tag08F5Input B S hS)
  (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
  (h08IK : LP26.Tag08IKInput B S hS) (h08IKp : Properness.Tag08IKInput B S hS)
  (hPq : LP26.PerfectQcohInput B S hS)
  (h08HP : LP26.Tag08HPInput B S hS) (h08FU : LP26.Tag08FU2Input B S hS)
  (h073B : LP26.Tag073BInput B S hS) (hqcs : LP26.OpenSubspaceQuasiCompactInput B S hS)
  (hiso : LP26.CoherentOfIsoInput B S hS) (hle : TensorIsLEInput B S hS)
  (hpt : Properness.PerfectTensorPseudoCoherentInput B S hS) (hN : ProperNoetherianInput B S hS)
  (h08GK : Properness.Tag08GKInput B S hS) (hps : Properness.ProperFiniteTypeSupportInput B S hS)
  (hft : Properness.CoherentFiniteTypeInput B S hS)
  (hFA : Tag08FAInput B S hS) (h08FAb : LP26.Tag08FABoundInput B S hS)
  (hIN : Tag08INInput B S hS) (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
  (hLE : Perfectness.AffinePushforwardLEInput B S hS) (hGE : Perfectness.PushforwardGEInput B S hS)
  (hGEt : Perfectness.PerfectTensorGEInput B S hS) (hLEt : Perfectness.PerfectTensorLEInput B S hS)
  (hpp : LP26.PerfectPullbackInput B S hS)
  (hF : FlatBaseChangeInput B S hS) (hA : CompIsoAgreeInput B S hS)
  (h08IR : Mates.Tag08IRInput B S hS) (hTF : Mates.TorIndependentOfFlatInput B S hS)
  (hTS : Mates.TorIndependentSymmInput B S hS) (h073B2 : LP26.Tag073BTwoInput B S hS)
  (hsrc : LP26.QuasiCompactSourceInput B S hS)
  (h32 : Conservative.Lemma32Statement B S hS) (h44 : ∀ hZ, RelPerfect.Lemma44Statement B S hS hZ)
  (hqs : Supported.AffineQuasiSeparatedInput B S hS)
  (hcomp : ∀ hZ, Conservative.QuasiAffineCompInput B (⊤_ Scheme.{u}) hZ)

include h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4 h08G8 h312 h4 h5 h08H4 h08IK h08IKp hPq
  h08HP h08FU h073B hqcs hiso hle hpt hN h08GK hps hft hFA h08FAb hIN hO hLE hGE hGEt hLEt hpp hF hA
  h08IR hTF hTS h073B2 hsrc h32 h44 hqs hcomp in
/-- **Lemma 12.2** (`lem:independence_for_rep_with_ff_or_eq`), as stated in
`Spaces/Statements/Main.lean`, from Proposition 10.11 (1) (`h1011`) and Corollary 9.4 (`h94`, used
only for "an equivalence"): in Setup 2.20, for `K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and
relatively perfect over each `Y_i`, whether `Φ_K` is fully faithful (resp. an equivalence) at
`p ∈ |S'|` does not depend on the representative of `p`. -/
theorem lemma_12_2_of (h1011 : Proposition1011OneStatement B S hS)
    (h94 : BaseChangeAdjoints.Corollary94Statement B S hS) : lemma_12_2Statement B S hS :=
  fun hZ _ _ _ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ _ hKq hKpc h1 h2 equiv x y hxy =>
    ⟨fFOrEquivOn_fibreTransform_of_point_eq h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4 h08G8
        h312 h4 h5 h08H4 h08IK h08IKp hPq h08HP h08FU h073B hqcs hiso hle hpt hN h08GK hps hft hFA
        h08FAb hIN hO hLE hGE hGEt hLEt hpp hF hA h08IR hTF hTS h073B2 hsrc h32 h44 hqs h1011 hZ
        (hcomp hZ) f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hKq hKpc h1 h2 equiv (fun _ => h94) x y hxy,
      fFOrEquivOn_fibreTransform_of_point_eq h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4 h08G8
        h312 h4 h5 h08H4 h08IK h08IKp hPq h08HP h08FU h073B hqcs hiso hle hpt hN h08GK hps hft hFA
        h08FAb hIN hO hLE hGE hGEt hLEt hpp hF hA h08IR hTF hTS h073B2 hsrc h32 h44 hqs h1011 hZ
        (hcomp hZ) f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hKq hKpc h1 h2 equiv (fun _ => h94) y x hxy.symm⟩

end Statement

end RelativeFM.Spaces.Openness
