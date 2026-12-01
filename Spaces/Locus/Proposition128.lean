/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.Dbcoh.Theorem616
import Spaces.Points.Residual
import Spaces.QuasiPerfectRest.Preservation
import Spaces.BoxGeneration.NonVacuity
import Spaces.Locus.OpenSubspace
import Spaces.Locus.CompactGenerator

/-!
# GL26 Proposition 12.8: the relatively perfect locus is open

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §12.2
(`sec:loci__weak_approx`), over algebraic spaces.

**Proposition 12.8** (`prop:relatively_perfect_locus`): let `S` be a Noetherian algebraic space,
`f_i : Y_i ⟶ S` proper flat morphisms and `K ∈ D^b_coh(Y₁ ×_S Y₂)`.  Then the collection of
`p ∈ |S|` such that `L(t'_p)^*K` is relatively perfect over `Y₁^p` (resp. `Y₂^p`) forms an open
subset.

## What is proved

* `relPerfLocusFst f₁ f₂ K`, `relPerfLocusSnd f₁ f₂ K`: the two loci, as sets of points of
  `|S|`: the `p` such that `L(t')^*K` is relatively perfect over `Y_i ×_S Spec k` for *some*
  representative `t : Spec k ⟶ S` of `p` (as for `Statements.fmLocus`; GL26 takes the residue
  field representative `t_p`).
* `proposition_12_8`: both loci are open.  `isOpen_relPerfLocusFst`, `isOpen_relPerfLocusSnd`:
  each locus is open, with flatness of the other morphism only.
* `relPerfLocusFst_eq_forall`, `relPerfLocusSnd_eq_forall`: "some representative" may be read as
  "every representative", so the choice of `t_p` is immaterial.
* `isRelativelyPerfect_baseChange_iff`: the criterion behind both, for one proper flat morphism
  `g : W ⟶ Y` over a proper `f : Y ⟶ S` and its base changes along the points of `S`.

## Proof

Let `g : W ⟶ Y` be `Y₁ ×_S Y₂ ⟶ Y₁` (proper and flat), `G` a compact generator of `D_qc(W)`,
`M = Rg_*(K ⊗^L G) ∈ D^b_coh(Y)` and `U ⊆ |Y|` the set of points at which the derived fibre of `M`
is perfect, open by Lemma 6.7 (`lem:perfect_locus_open`).  For a representative `t : Spec k ⟶ S`
of `p`, with `t₁ : Y ×_S Spec k ⟶ Y` and `γ : W ×_S Spec k ⟶ Y ×_S Spec k`,

  `L(t')^*K` is `γ`-perfect  ⟺  every point of `|Y|` over `p` lies in `U`

(`isRelativelyPerfect_baseChange_iff`), so the locus is the complement of `|f|(|Y| ∖ U)`, which
is closed because `f` is proper.

* "⇒": `L(t')^*K` is `γ`-quasi-perfect (Lemma 5.7), so `Lt₁^*M ≅ Rγ_*L(t')^*(K ⊗^L G)` (flat
  base change) is perfect, and every point of `|Y|` over `p` has a representative factoring
  through `t₁` (`Dbcoh.exists_representative_over`; Lemma 2.8 and Stacks 03H4).
* "⇐": if every point of `|Y|` over `p` lies in `U`, then `t₁` factors through the open subspace
  `j : U' ⟶ Y` with underlying set `U` (`Locus.openSubspace`, Stacks 03BZ); `Lj^*M` is perfect by
  Proposition 3.12, hence so is `Lt₁^*M ≅ Rγ_*(L(t')^*K ⊗^L L(t')^*G)`; `L(t')^*G` is a compact
  generator (`t'` is quasi-affine, `Locus.isCompactGeneratorQc_pull`), so `L(t')^*K` is
  `γ`-quasi-perfect (`QuasiPerfectRest.isQuasiPerfect_of_compactGenerator`), hence `γ`-perfect by
  Proposition 6.2.

## Deviations

Deviation (proof): For the inclusion `|S| ∖ S₁ ⊆ |f₁|(|Y₁| ∖ U)`, the Lean proof shows the
contrapositive: if `|f₁|⁻¹(p) ⊆ U`, then `t^p_1 : Y^p_1 ⟶ Y₁` factors through the open subspace
`j : U' ⟶ Y₁` with underlying set `U` (Stacks 03BZ); `Lj^*M ∈ D^b_coh(U')` (`j` is flat) is
perfect by Proposition 3.12 (`prop:perfectness`), so `L(t^p_1)^*M` is perfect and `p ∈ S₁`.  GL26
applies Proposition 3.12 on the fibre `Y^p_1` to `L(t^p_1)^*M`, which is pseudocoherent but need
not be bounded (`t^p_1` is not flat).

Deviation (proof): The compact generator is an arbitrary compact generator `G` of
`D_qc(Y₁ ×_S Y₂)`, and `L(t'_p)^*G` is a compact generator because `t'_p` is quasi-affine; GL26
takes `G = L(g₁)^*G₁ ⊗^L L(g₂)^*G₂` and uses Lemma 5.4 (`lem:neeman2023cor5_10`) for its
pullback.  "Relatively perfect iff `R(g^p_1)_*` of the twist is perfect" is obtained from
Lemma 5.7 (`lem:f_perf_implies_perf_preserved`) and Proposition 6.2 (`prop:stacky_all_coincide`)
in place of Theorem 1.3 (`thm:stacky_all_coincide`); tor-independent base change (Stacks 08IQ,
08IR) is flat base change here, `g₁` being flat.

Deviation (stronger): The openness of the locus over `Y₁` uses only `f₁` proper and `f₂` proper
and flat (`isOpen_relPerfLocusFst`), and over `Y₂` only `f₁` proper and flat and `f₂` proper.

## Premises

Statements of GL26 results proved in `SpacesVerified` (hypotheses in `Spaces`):
`Lemma67Statement` (Lemma 6.7, `lem:perfect_locus_open`; `SpacesVerified/Lemma67.lean`,
`lemma_6_7_unconditional`), `Properness.Proposition312_3_1Statement`,
`Dbcoh.Proposition312SomeClosedStatement` (Proposition 3.12), `Conservative.Lemma32Statement`
(Lemma 3.2).  `Properness.Proposition62Statement` is GL26 Proposition 6.2, proved
(`Properness.proposition_6_2`).  AxiomMath inputs: those of `Spaces/Dbcoh/Reflecting.lean`, of
`QuasiPerfectRest.isQuasiPerfect_of_compactGenerator`, of
`BoxGeneration.exists_isCompactGeneratorQc`, `LP26.OpenSubspaceQuasiCompactInput`,
`Conservative.FlatPullbackExactInput`.

## Non-vacuity

`Spaces/Locus/NonVacuity.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Locus

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.RelPerfect
open RelativeFM.Spaces.Perfectness RelativeFM.Spaces.Properness RelativeFM.Spaces.Dbcoh
open RelativeFM.Spaces.BoxGeneration RelativeFM.Spaces.Supported

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The loci and the statement of Lemma 6.7 -/

section Loci

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- **The relatively perfect locus over `Y₁`** (GL26 Proposition 12.8,
`prop:relatively_perfect_locus`): the points `p ∈ |S'|` such that `L(t')^*K` is relatively
perfect over `Y₁ ×_{S'} Spec k` for some representative `t : Spec k ⟶ S'` of `p` (equivalently
for every one, `relPerfLocusFst_eq_forall`). -/
def relPerfLocusFst (K : D B S hS (pullback f₁ f₂)) : Set (Pts S') :=
  {p | ∃ x : Representative S', x.Represents p ∧
    IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
      (baseChangeKernel f₁ f₂ x.hom K)}

/-- **The relatively perfect locus over `Y₂`** (GL26 Proposition 12.8,
`prop:relatively_perfect_locus`): the points `p ∈ |S'|` such that `L(t')^*K` is relatively
perfect over `Y₂ ×_{S'} Spec k` for some representative `t : Spec k ⟶ S'` of `p`. -/
def relPerfLocusSnd (K : D B S hS (pullback f₁ f₂)) : Set (Pts S') :=
  {p | ∃ x : Representative S', x.Represents p ∧
    IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
      (baseChangeKernel f₁ f₂ x.hom K)}

end Loci

/-- **Lemma 6.7** (`lem:perfect_locus_open`): let `X` be a Noetherian algebraic space.  For any
`E ∈ D^b_coh(X)`, the collection of `p ∈ |X|` such that `Ls^*E` is perfect, where
`s : Spec k ⟶ X` is a representative of `p`, is open in `|X|`.  Proved in `SpacesVerified`
(`SpacesVerified.Lemma67.lemma_6_7_unconditional`, of which this is the statement); here it is a
premise. -/
def Lemma67Statement (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) : Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {X : AlgebraicSpaces B S hS}, IsNoetherianSpace hZ X →
    ∀ {E : D B S hS X}, DbCoh X E →
      IsOpen {p : Pts X | ∃ s : Representative X, s.Represents p ∧
        Perf s.space ((pull s.hom).obj E)}

/-! ### The criterion for one proper flat morphism -/

section Criterion

variable (h312 : Proposition312_3_1Statement (B := B) (S := S) (hS := hS))
  (h312c : Proposition312SomeClosedStatement B S hS)
  (h62 : Proposition62Statement (B := B) (S := S) (hS := hS))
  (h67 : Lemma67Statement B S hS) (h32 : Conservative.Lemma32Statement B S hS)
  (h08IK : Tag08IKInput B S hS) (h08GK : Tag08GKInput B S hS)
  (hps : ProperFiniteTypeSupportInput B S hS) (hft : CoherentFiniteTypeInput B S hS)
  (hpct : PerfectTensorPseudoCoherentInput B S hS)
  (h08F4 : Tag08F4Input B S hS) (h08FA : Tag08FAInput B S hS) (h08F5 : Tag08F5Input B S hS)
  (h08FAb : LP26.Tag08FABoundInput B S hS) (hPq : LP26.PerfectQcohInput B S hS)
  (h08IN : BaseChange.Tag08INInput B S hS) (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
  (hLE : AffinePushforwardLEInput B S hS) (hGE : PushforwardGEInput B S hS)
  (hGEt : PerfectTensorGEInput B S hS) (hLEt : PerfectTensorLEInput B S hS)
  (hF : BaseChange.FlatBaseChangeInput B S hS) (hpp : LP26.PerfectPullbackInput B S hS)
  (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
  (hZ : B.Contains (⊤_ Scheme.{u}))
  (hN : ProperNoetherianInput B S hS) (hqs : Supported.AffineQuasiSeparatedInput B S hS)
  (hex : Conservative.FlatPullbackExactInput B S hS)
  (hqcO : LP26.OpenSubspaceQuasiCompactInput B S hS)
  (h06 : Tag06UQInput B S hS) (h09M8 : LP26.Tag09M8Input B S hS)
  (h073B : LP26.Tag073BInput B S hS) (h073B2 : LP26.Tag073BTwoInput B S hS)
  (hsuppT : SupportTriangulatedInput B S hS) (h08F3 : Tag08F3Input B S hS)
  (h0AEC : Tag0AECInput B S hS) (h0AED : Tag0AEDInput B S hS) (h0GFD : Tag0GFDInput B S hS)
  {S' Y W : AlgebraicSpaces B S hS} (f : Y ⟶ S') (g : W ⟶ Y)

/-- The points of `|Y|` at which the derived fibre of `M` is perfect (the set of GL26
Lemma 6.7, `lem:perfect_locus_open`). -/
def perfectFibreLocus (M : D B S hS Y) : Set (Pts Y) :=
  {q | ∃ s : Representative Y, s.Represents q ∧ Perf s.space ((pull s.hom).obj M)}

/-- Every point of `Y ×_{S'} Spec k` lies over the point of `|S'|` represented by
`x : Spec k ⟶ S'` (`|Spec k|` is a single point, GL26 Lemma 2.8). -/
theorem ptsMap_ptsMap_fst (x : Representative S') (a : Pts (pullback f x.hom)) :
    ptsMap f (ptsMap (pullback.fst f x.hom) a) = x.point := by
  have h₁ : ptsMap f (ptsMap (pullback.fst f x.hom) a) =
      ptsMap x.hom (ptsMap (pullback.snd f x.hom) a) := by
    have := congrArg (fun m => ptsMap m a) (pullback.condition (f := f) (g := x.hom))
    simpa only [ptsMap, ObjectProperty.FullSubcategory.comp_hom, pointsMap_comp,
      Function.comp_apply] using this
  have h₂ : ptsMap x.hom (ptsMap (pullback.snd f x.hom) a) ∈
      ({(Points.ofHom x.hom).point} : Set (Pts S')) :=
    (Points.range_ptsMap x.hom).subset ⟨_, rfl⟩
  rw [Points.ofHom_hom x] at h₂
  exact h₁.trans (Set.mem_singleton_iff.1 h₂)

include h312 h08IK h08GK hps hft hpct h08FA h08F5 h08FAb hPq h08IN hO hLE hGE hGEt hLEt hF hpp
  h08H4 hZ hN hqs in
/-- **Proposition 12.8, "⇒"** (GL26's argument): let `f : Y ⟶ S'` be proper, `g : W ⟶ Y` proper
and flat, `K ∈ D_qc(W)` pseudo-coherent and `P ∈ Perf(W)`.  Let
`x : Spec k ⟶ S'` be a representative and `c' : W' ⟶ W`, `γ : W' ⟶ Y ×_{S'} Spec k` the base
change of `g` along `Y ×_{S'} Spec k ⟶ Y`.  If `L(c')^*K` is `γ`-perfect, then the derived fibre
of `Rg_*(K ⊗^L P)` at every point of `|Y|` over `[x]` is perfect. -/
theorem mem_perfectFibreLocus_of_isRelativelyPerfect (hf : IsProperHom f)
    (hg : IsProperHom g) (hgfl : IsFlatHom g) {K : D B S hS W}
    (hKq : Dqc W K) (hKpc : IsPseudoCoherent W K) {P : D B S hS W} (hP : Perf W P)
    (x : Representative S') {W' : AlgebraicSpaces B S hS} {c' : W' ⟶ W}
    {γ : W' ⟶ pullback f x.hom} (sq : IsPullback c' γ g (pullback.fst f x.hom))
    (h : IsRelativelyPerfect γ ((pull c').obj K)) {q : Pts Y} (hq : ptsMap f q = x.point) :
    q ∈ perfectFibreLocus ((push g).obj (tensorObj K P)) := by
  have hA := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f x.hom)
    (isNoetherianSpace_space hqs hZ x) (isProperHom_snd hf)
  have hγ : IsProperHom γ := (isProper_isStableUnderBaseChange B S hS).of_isPullback sq hg
  have hW' := isNoetherianSpace_of_isProperHom hN hZ γ hA hγ
  have h₁ := perf_pull_push_tensorObj h312 h08IK h08GK hps hft hpct h08FA h08F5 h08FAb hPq h08IN
    hO hLE hGE hGEt hLEt hF hpp h08H4 hZ sq hg.2.1.2
    (isQuasiSeparated_of_isSeparated B S hS hg.1) hgfl hA hW' hγ hKq hKpc h hP
  obtain ⟨y₀, hy₀⟩ := exists_represents q
  obtain ⟨y, e, hy, hye⟩ := exists_representative_over f y₀ x (by rw [hy₀]; exact hq.symm)
  have h₂ : Perf y.space ((pull (pullback.lift y.hom e hye ≫ pullback.fst f x.hom)).obj
      ((push g).obj (tensorObj K P))) :=
    RingedSite.IsPerfect.of_iso _ (hpp (pullback.lift y.hom e hye) _ h₁)
      ((BaseChange.pullComp B S hS _ _).app _).symm
  rw [pullback.lift_fst] at h₂
  exact ⟨y, hy.trans hy₀, h₂⟩

include h312c h62 h32 h08IK h08GK hps hft hpct h08F4 h08FA h08F5 hPq hO hGEt hLEt hF hpp h08H4 hN
  hqs hex hqcO h06 h09M8 h073B h073B2 hsuppT h08F3 h0AED h0GFD in
/-- **Proposition 12.8, "⇐"**: let `f : Y ⟶ S'` be proper with `S'` Noetherian, `g : W ⟶ Y`
proper and flat, `K ∈ D^b_coh(W)` and `G` a compact generator of `D_qc(W)`, such that the set
`U ⊆ |Y|` of points at which the derived fibre of `M = Rg_*(K ⊗^L G)` is perfect is open.  Let
`x : Spec k ⟶ S'` be a representative and `c' : W' ⟶ W`, `γ : W' ⟶ Y ×_{S'} Spec k` the base
change of `g` along `t₁ : Y ×_{S'} Spec k ⟶ Y`.  If every point of `|Y|` over `[x]` lies in `U`,
then `L(c')^*K` is `γ`-perfect.

`t₁` factors through the open subspace `j : U' ⟶ Y` with `|U'| = U`, on which `Lj^*M` is perfect
by Proposition 3.12 (`h312c`); so `Lt₁^*M ≅ Rγ_*(L(c')^*K ⊗^L L(c')^*G)` is perfect, `L(c')^*G`
is a compact generator (`c'` is quasi-affine), and Proposition 6.2 (`h62`) applies.  This is the
changed proof of the inclusion `|S| ∖ S₁ ⊆ |f₁|(|Y₁| ∖ U)` (maintainer, 30 November 2026; module
docstring). -/
theorem isRelativelyPerfect_of_forall_mem_perfectFibreLocus (hS' : IsNoetherianSpace hZ S')
    (hf : IsProperHom f) (hg : IsProperHom g) (hgfl : IsFlatHom g) {K : D B S hS W}
    (hK : DbCoh W K) (G : Space.QuasicoherentDerivedCategory.{u, u} B S hS W.1 W.2)
    (hG : IsCompactGeneratorQc G)
    (hU : IsOpen (perfectFibreLocus ((push g).obj (tensorObj K (qcObj G)))))
    (x : Representative S') {W' : AlgebraicSpaces B S hS} {c' : W' ⟶ W}
    {γ : W' ⟶ pullback f x.hom} (sq : IsPullback c' γ g (pullback.fst f x.hom))
    (hall : ∀ q : Pts Y, ptsMap f q = x.point →
      q ∈ perfectFibreLocus ((push g).obj (tensorObj K (qcObj G)))) :
    IsRelativelyPerfect γ ((pull c').obj K) := by
  have hKq : Dqc W K := hK.1.2
  have hY := isNoetherianSpace_of_isProperHom hN hZ f hS' hf
  have hW := isNoetherianSpace_of_isProperHom hN hZ g hY hg
  have hA := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f x.hom)
    (isNoetherianSpace_space hqs hZ x) (isProperHom_snd hf)
  have hγ : IsProperHom γ := (isProper_isStableUnderBaseChange B S hS).of_isPullback sq hg
  have hW' := isNoetherianSpace_of_isProperHom hN hZ γ hA hγ
  have hgqc : IsQuasiCompact B S hS g.hom := hg.2.1.2
  have hgqs : IsQuasiSeparated B S hS g.hom := isQuasiSeparated_of_isSeparated B S hS hg.1
  have hGp : Perf W (qcObj G) := (h09M8 hZ W hW.1 hW.2.1 G).1 hG.1
  -- `M = Rg_*(K ⊗^L G) ∈ D^b_coh(Y)`
  have hM := dbCoh_push_tensorObj h08IK h08GK hps hft hpct h08F5 hPq hGEt hLEt hZ g hY hW hg hK hGp
  -- the open subspace `j : U' ⟶ Y` with `|U'| = U`, through which `t₁` factors
  have hr : Set.range (ptsMap (pullback.fst f x.hom)) ⊆
      perfectFibreLocus ((push g).obj (tensorObj K (qcObj G))) := by
    rintro _ ⟨a, rfl⟩
    exact hall _ (ptsMap_ptsMap_fst f x a)
  -- `Lj^*M` is perfect: Proposition 3.12 on `U'`
  have hjM : Perf (openSubspace _ hU)
      ((pull (openSubspaceι _ hU)).obj ((push g).obj (tensorObj K (qcObj G)))) := by
    refine h312c hZ (isQuasiCompactSpace_openSubspace _ hU hqcO hZ hY)
      (isAbsolutelyQuasiSeparated_openSubspace _ hU hZ hY.2.1)
      (dbqc_pull_of_isFlat h08F4 hex _ (isFlatHom_openSubspaceι _ hU) hM.1)
      (h08H4 _ _ hM.2) fun u _ => ?_
    obtain ⟨s, hs, hsP⟩ : ptsMap (openSubspaceι _ hU) u ∈
        perfectFibreLocus ((push g).obj (tensorObj K (qcObj G))) :=
      (range_ptsMap_openSubspaceι _ hU).subset ⟨u, rfl⟩
    obtain ⟨y₀, hy₀⟩ := exists_represents u
    obtain ⟨y, e, hy, hye⟩ := exists_representative_over (openSubspaceι _ hU) y₀ s
      (by rw [hy₀]; exact hs)
    have h₂ : Perf y.space ((pull (y.hom ≫ openSubspaceι _ hU)).obj
        ((push g).obj (tensorObj K (qcObj G)))) := by
      rw [hye]
      exact RingedSite.IsPerfect.of_iso _ (hpp e _ hsP)
        ((BaseChange.pullComp B S hS e s.hom).app _).symm
    exact ⟨y, hy.trans hy₀, dbqc_of_perf hPq h08F5 hGEt hLEt hO
      (isQuasiCompactSpace_yoneda_of_isAffine B S hS _
        (inferInstanceAs (IsAffine (Spec (.of y.carrier)))))
      (RingedSite.IsPerfect.of_iso _ h₂ ((BaseChange.pullComp B S hS _ _).app _))⟩
  -- hence `Lt₁^*M` is perfect
  have h₁ : Perf (pullback f x.hom) ((pull (pullback.fst f x.hom)).obj
      ((push g).obj (tensorObj K (qcObj G)))) := by
    have h := RingedSite.IsPerfect.of_iso _
      (hpp (openSubspaceLift _ hU (pullback.fst f x.hom) hr) _ hjM)
      ((BaseChange.pullComp B S hS _ _).app _).symm
    rwa [openSubspaceLift_ι] at h
  -- flat base change: `Rγ_*(L(c')^*K ⊗^L L(c')^*G)` is perfect
  have hbc := hF sq hgqc hgqs hgfl _ (h08F5 W K (qcObj G) hKq G.property)
  have h₂ : Perf (pullback f x.hom)
      ((push γ).obj (tensorObj ((pull c').obj K) ((pull c').obj (qcObj G)))) :=
    RingedSite.IsPerfect.of_iso _ h₁
      (@asIso _ _ _ _ _ hbc ≪≫ (push γ).mapIso (RelPerfect.pullTensorIso c' K (qcObj G)))
  -- `L(c')^*G` is a compact generator, `c'` being quasi-affine
  have hc' : IsQuasiAffineHom c' :=
    IsQuasiAffineHom.of_isPullback (AlgebraicSpaces.isPullback_hom B S hS sq.flip)
      (IsQuasiAffineHom.of_isPullback
        (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f x.hom).flip)
        (Points.Representative.isQuasiAffineHom_hom hS'.2.1 x))
  obtain ⟨hGq', hG'⟩ := isCompactGeneratorQc_pull h32 hZ h08F4 h08FA h09M8 hpp h073B h073B2 c'
    hc' hW'.1 hW'.2.1 hW.1 hW.2.1 G hG
  have hq : IsQuasiPerfect γ ((pull c').obj K) :=
    QuasiPerfectRest.isQuasiPerfect_of_compactGenerator hZ h06 h08F5 h08FA h09M8 hPq hsuppT h08F3
      h0AED h0GFD γ hW'.1 hW'.2.1 hA.1 hA.2.1 hγ.2.1.2
      (isQuasiSeparated_of_isSeparated B S hS hγ.1) (h08F4 c' K hKq) ⟨_, hGq'⟩ hG' h₂
  exact (h62 hZ γ hA hW' hγ _
    (dminusCoh_of_isPseudoCoherent h08IK hZ hW' (h08F4 c' K hKq) (h08H4 c' K hK.2))).1.2 hq

include h312 h312c h62 h67 h32 h08IK h08GK hps hft hpct h08F4 h08FA h08F5 h08FAb hPq h08IN hO hLE
  hGE hGEt hLEt hF hpp h08H4 hN hqs hex hqcO h06 h09M8 h073B h073B2 hsuppT h08F3 h0AEC h0AED
  h0GFD in
/-- **The criterion behind Proposition 12.8** (`prop:relatively_perfect_locus`): let
`f : Y ⟶ S'` be proper with `S'` Noetherian, `g : W ⟶ Y` proper and flat and `K ∈ D^b_coh(W)`.
There is a closed subset `C ⊆ |S'|` such that, for every representative `x : Spec k ⟶ S'` and the
base change `c' : W' ⟶ W`, `γ : W' ⟶ Y ×_{S'} Spec k` of `g` along `Y ×_{S'} Spec k ⟶ Y`,
`L(c')^*K` is `γ`-perfect iff `[x] ∉ C`.

`C = |f|(|Y| ∖ U)`, `U` the open set of points at which the derived fibre of `Rg_*(K ⊗^L G)` is
perfect (Lemma 6.7, `h67`), for a compact generator `G` of `D_qc(W)`. -/
theorem isRelativelyPerfect_baseChange_iff (hS' : IsNoetherianSpace hZ S') (hf : IsProperHom f)
    (hg : IsProperHom g) (hgfl : IsFlatHom g) {K : D B S hS W} (hK : DbCoh W K) :
    ∃ C : Set (Pts S'), IsClosed C ∧
      ∀ (x : Representative S') {W' : AlgebraicSpaces B S hS} {c' : W' ⟶ W}
        {γ : W' ⟶ pullback f x.hom}, IsPullback c' γ g (pullback.fst f x.hom) →
        (IsRelativelyPerfect γ ((pull c').obj K) ↔ x.point ∉ C) := by
  have hY := isNoetherianSpace_of_isProperHom hN hZ f hS' hf
  have hW := isNoetherianSpace_of_isProperHom hN hZ g hY hg
  obtain ⟨G, hG⟩ := exists_isCompactGeneratorQc h06 hsuppT h0AEC h0AED h09M8 W hW.1 hZ hW.2.1
  have hGp : Perf W (qcObj G) := (h09M8 hZ W hW.1 hW.2.1 G).1 hG.1
  have hU : IsOpen (perfectFibreLocus ((push g).obj (tensorObj K (qcObj G)))) :=
    h67 hZ hY (dbCoh_push_tensorObj h08IK h08GK hps hft hpct h08F5 hPq hGEt hLEt hZ g hY hW hg hK
      hGp)
  refine ⟨ptsMap f '' (perfectFibreLocus ((push g).obj (tensorObj K (qcObj G))))ᶜ,
    isClosedMap_ptsMap_of_isProperHom f hf _ hU.isClosed_compl, fun x W' c' γ sq => ⟨?_, ?_⟩⟩
  · rintro h ⟨q, hqU, hq⟩
    exact hqU (mem_perfectFibreLocus_of_isRelativelyPerfect h312 h08IK h08GK hps hft hpct h08FA
      h08F5 h08FAb hPq h08IN hO hLE hGE hGEt hLEt hF hpp h08H4 hZ hN hqs f g hf hg hgfl hK.1.2
      hK.2 hGp x sq h hq)
  · intro hx
    refine isRelativelyPerfect_of_forall_mem_perfectFibreLocus h312c h62 h32 h08IK h08GK hps hft
      hpct h08F4 h08FA h08F5 hPq hO hGEt hLEt hF hpp h08H4 hZ hN hqs hex hqcO h06 h09M8
      h073B h073B2 hsuppT h08F3 h0AED h0GFD f g hS' hf hg hgfl hK G hG hU x sq fun q hq => ?_
    by_contra hqU
    exact hx ⟨q, hqU, hq⟩

end Criterion

/-! ### Proposition 12.8 -/

section Proposition

variable (h312 : Proposition312_3_1Statement (B := B) (S := S) (hS := hS))
  (h312c : Proposition312SomeClosedStatement B S hS)
  (h62 : Proposition62Statement (B := B) (S := S) (hS := hS))
  (h67 : Lemma67Statement B S hS) (h32 : Conservative.Lemma32Statement B S hS)
  (h08IK : Tag08IKInput B S hS) (h08GK : Tag08GKInput B S hS)
  (hps : ProperFiniteTypeSupportInput B S hS) (hft : CoherentFiniteTypeInput B S hS)
  (hpct : PerfectTensorPseudoCoherentInput B S hS)
  (h08F4 : Tag08F4Input B S hS) (h08FA : Tag08FAInput B S hS) (h08F5 : Tag08F5Input B S hS)
  (h08FAb : LP26.Tag08FABoundInput B S hS) (hPq : LP26.PerfectQcohInput B S hS)
  (h08IN : BaseChange.Tag08INInput B S hS) (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
  (hLE : AffinePushforwardLEInput B S hS) (hGE : PushforwardGEInput B S hS)
  (hGEt : PerfectTensorGEInput B S hS) (hLEt : PerfectTensorLEInput B S hS)
  (hF : BaseChange.FlatBaseChangeInput B S hS) (hpp : LP26.PerfectPullbackInput B S hS)
  (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
  (hZ : B.Contains (⊤_ Scheme.{u}))
  (hN : ProperNoetherianInput B S hS) (hqs : Supported.AffineQuasiSeparatedInput B S hS)
  (hex : Conservative.FlatPullbackExactInput B S hS)
  (hqcO : LP26.OpenSubspaceQuasiCompactInput B S hS)
  (h06 : Tag06UQInput B S hS) (h09M8 : LP26.Tag09M8Input B S hS)
  (h073B : LP26.Tag073BInput B S hS) (h073B2 : LP26.Tag073BTwoInput B S hS)
  (hsuppT : SupportTriangulatedInput B S hS) (h08F3 : Tag08F3Input B S hS)
  (h0AEC : Tag0AECInput B S hS) (h0AED : Tag0AEDInput B S hS) (h0GFD : Tag0GFDInput B S hS)
  {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

include h312 h312c h62 h67 h32 h08IK h08GK hps hft hpct h08F4 h08FA h08F5 h08FAb hPq h08IN hO hLE
  hGE hGEt hLEt hF hpp h08H4 hN hqs hex hqcO h06 h09M8 h073B h073B2 hsuppT h08F3 h0AEC h0AED
  h0GFD in
/-- **Proposition 12.8 over `Y₁`, pointwise**: for `S'` Noetherian, `f₁` proper, `f₂` proper and
flat and `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`, there is a closed `C ⊆ |S'|` such that for every
`t : Spec k ⟶ S'`, `L(t')^*K` is relatively perfect over `Y₁ ×_{S'} Spec k` iff `[t] ∉ C`. -/
theorem isRelPerfOverFst_baseChangeKernel_iff (hS' : IsNoetherianSpace hZ S')
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K) :
    ∃ C : Set (Pts S'), IsClosed C ∧ ∀ x : Representative S',
      (IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (baseChangeKernel f₁ f₂ x.hom K) ↔ x.point ∉ C) := by
  obtain ⟨C, hC, h⟩ := isRelativelyPerfect_baseChange_iff h312 h312c h62 h67 h32 h08IK h08GK hps
    hft hpct h08F4 h08FA h08F5 h08FAb hPq h08IN hO hLE hGE hGEt hLEt hF hpp h08H4 hZ hN hqs hex
    hqcO h06 h09M8 h073B h073B2 hsuppT h08F3 h0AEC h0AED h0GFD f₁ (pullback.fst f₁ f₂) hS'
    hf₁ (isProperHom_fst hf₂)
    (Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ f₂).flip hfl₂) hK
  exact ⟨C, hC, fun x => h x (isPullback_cubeMap_fst f₁ f₂ x.hom)⟩

include h312 h312c h62 h67 h32 h08IK h08GK hps hft hpct h08F4 h08FA h08F5 h08FAb hPq h08IN hO hLE
  hGE hGEt hLEt hF hpp h08H4 hN hqs hex hqcO h06 h09M8 h073B h073B2 hsuppT h08F3 h0AEC h0AED
  h0GFD in
/-- **Proposition 12.8 over `Y₂`, pointwise**: for `S'` Noetherian, `f₁` proper and flat, `f₂`
proper and `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`, there is a closed `C ⊆ |S'|` such that for every
`t : Spec k ⟶ S'`, `L(t')^*K` is relatively perfect over `Y₂ ×_{S'} Spec k` iff `[t] ∉ C`. -/
theorem isRelPerfOverSnd_baseChangeKernel_iff (hS' : IsNoetherianSpace hZ S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K) :
    ∃ C : Set (Pts S'), IsClosed C ∧ ∀ x : Representative S',
      (IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (baseChangeKernel f₁ f₂ x.hom K) ↔ x.point ∉ C) := by
  obtain ⟨C, hC, h⟩ := isRelativelyPerfect_baseChange_iff h312 h312c h62 h67 h32 h08IK h08GK hps
    hft hpct h08F4 h08FA h08F5 h08FAb hPq h08IN hO hLE hGE hGEt hLEt hF hpp h08H4 hZ hN hqs hex
    hqcO h06 h09M8 h073B h073B2 hsuppT h08F3 h0AEC h0AED h0GFD f₂ (pullback.snd f₁ f₂) hS'
    hf₂ (isProperHom_snd hf₁)
    (Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ f₂) hfl₁) hK
  exact ⟨C, hC, fun x => h x (isPullback_cubeMap_snd f₁ f₂ x.hom)⟩

/-- A set of points defined by a condition on representatives that only depends on the point
(through a closed set `C`) is the complement of `C`, for "some" and for "every"
representative. -/
theorem locus_eq_compl {P : Representative S' → Prop} {C : Set (Pts S')}
    (h : ∀ x : Representative S', P x ↔ x.point ∉ C) :
    {p : Pts S' | ∃ x : Representative S', x.Represents p ∧ P x} = Cᶜ ∧
      {p : Pts S' | ∀ x : Representative S', x.Represents p → P x} = Cᶜ := by
  refine ⟨Set.ext fun p => ⟨?_, fun hp => ?_⟩, Set.ext fun p => ⟨fun hp => ?_, ?_⟩⟩
  · rintro ⟨x, rfl, hx⟩
    exact (h x).1 hx
  · obtain ⟨x, hx⟩ := exists_represents p
    exact ⟨x, hx, (h x).2 (hx ▸ hp)⟩
  · obtain ⟨x, hx⟩ := exists_represents p
    exact hx ▸ (h x).1 (hp x hx)
  · rintro hp x rfl
    exact (h x).2 hp

include h312 h312c h62 h67 h32 h08IK h08GK hps hft hpct h08F4 h08FA h08F5 h08FAb hPq h08IN hO hLE
  hGE hGEt hLEt hF hpp h08H4 hN hqs hex hqcO h06 h09M8 h073B h073B2 hsuppT h08F3 h0AEC h0AED
  h0GFD in
/-- **Proposition 12.8, over `Y₁`** (`prop:relatively_perfect_locus`): let `S'` be a Noetherian
algebraic space, `f₁ : Y₁ ⟶ S'` proper, `f₂ : Y₂ ⟶ S'` proper and flat and
`K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  The set of `p ∈ |S'|` such that `L(t')^*K` is relatively perfect over
`Y₁ ×_{S'} Spec k`, for a representative `t : Spec k ⟶ S'` of `p`, is open.  GL26 assumes also
`f₁` flat; not used. -/
theorem isOpen_relPerfLocusFst (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : DbCoh _ K) : IsOpen (relPerfLocusFst f₁ f₂ K) := by
  obtain ⟨C, hC, h⟩ := isRelPerfOverFst_baseChangeKernel_iff h312 h312c h62 h67 h32 h08IK h08GK
    hps hft hpct h08F4 h08FA h08F5 h08FAb hPq h08IN hO hLE hGE hGEt hLEt hF hpp h08H4 hZ hN hqs
    hex hqcO h06 h09M8 h073B h073B2 hsuppT h08F3 h0AEC h0AED h0GFD f₁ f₂ hS' hf₁ hf₂ hfl₂ hK
  rw [relPerfLocusFst, (locus_eq_compl h).1]
  exact hC.isOpen_compl

include h312 h312c h62 h67 h32 h08IK h08GK hps hft hpct h08F4 h08FA h08F5 h08FAb hPq h08IN hO hLE
  hGE hGEt hLEt hF hpp h08H4 hN hqs hex hqcO h06 h09M8 h073B h073B2 hsuppT h08F3 h0AEC h0AED
  h0GFD in
/-- **Proposition 12.8, over `Y₂`** (`prop:relatively_perfect_locus`): let `S'` be a Noetherian
algebraic space, `f₁ : Y₁ ⟶ S'` proper and flat, `f₂ : Y₂ ⟶ S'` proper and
`K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  The set of `p ∈ |S'|` such that `L(t')^*K` is relatively perfect over
`Y₂ ×_{S'} Spec k`, for a representative `t : Spec k ⟶ S'` of `p`, is open. -/
theorem isOpen_relPerfLocusSnd (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : DbCoh _ K) : IsOpen (relPerfLocusSnd f₁ f₂ K) := by
  obtain ⟨C, hC, h⟩ := isRelPerfOverSnd_baseChangeKernel_iff h312 h312c h62 h67 h32 h08IK h08GK
    hps hft hpct h08F4 h08FA h08F5 h08FAb hPq h08IN hO hLE hGE hGEt hLEt hF hpp h08H4 hZ hN hqs
    hex hqcO h06 h09M8 h073B h073B2 hsuppT h08F3 h0AEC h0AED h0GFD f₁ f₂ hS' hf₁ hfl₁ hf₂ hK
  rw [relPerfLocusSnd, (locus_eq_compl h).1]
  exact hC.isOpen_compl

include h312 h312c h62 h67 h32 h08IK h08GK hps hft hpct h08F4 h08FA h08F5 h08FAb hPq h08IN hO hLE
  hGE hGEt hLEt hF hpp h08H4 hN hqs hex hqcO h06 h09M8 h073B h073B2 hsuppT h08F3 h0AEC h0AED
  h0GFD in
/-- **The relatively perfect locus over `Y₁` does not depend on the representative**: `L(t')^*K`
is relatively perfect over `Y₁ ×_{S'} Spec k` for some representative `t` of `p` iff for every
one.  So the locus of GL26 Proposition 12.8 (`prop:relatively_perfect_locus`), defined with the
residue field representative `t_p`, is `relPerfLocusFst f₁ f₂ K`. -/
theorem relPerfLocusFst_eq_forall (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : DbCoh _ K) :
    relPerfLocusFst f₁ f₂ K = {p | ∀ x : Representative S', x.Represents p →
      IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (baseChangeKernel f₁ f₂ x.hom K)} := by
  obtain ⟨C, -, h⟩ := isRelPerfOverFst_baseChangeKernel_iff h312 h312c h62 h67 h32 h08IK h08GK
    hps hft hpct h08F4 h08FA h08F5 h08FAb hPq h08IN hO hLE hGE hGEt hLEt hF hpp h08H4 hZ hN hqs
    hex hqcO h06 h09M8 h073B h073B2 hsuppT h08F3 h0AEC h0AED h0GFD f₁ f₂ hS' hf₁ hf₂ hfl₂ hK
  rw [relPerfLocusFst, (locus_eq_compl h).1, (locus_eq_compl h).2]

include h312 h312c h62 h67 h32 h08IK h08GK hps hft hpct h08F4 h08FA h08F5 h08FAb hPq h08IN hO hLE
  hGE hGEt hLEt hF hpp h08H4 hN hqs hex hqcO h06 h09M8 h073B h073B2 hsuppT h08F3 h0AEC h0AED
  h0GFD in
/-- **The relatively perfect locus over `Y₂` does not depend on the representative**; as
`relPerfLocusFst_eq_forall`. -/
theorem relPerfLocusSnd_eq_forall (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : DbCoh _ K) :
    relPerfLocusSnd f₁ f₂ K = {p | ∀ x : Representative S', x.Represents p →
      IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (baseChangeKernel f₁ f₂ x.hom K)} := by
  obtain ⟨C, -, h⟩ := isRelPerfOverSnd_baseChangeKernel_iff h312 h312c h62 h67 h32 h08IK h08GK
    hps hft hpct h08F4 h08FA h08F5 h08FAb hPq h08IN hO hLE hGE hGEt hLEt hF hpp h08H4 hZ hN hqs
    hex hqcO h06 h09M8 h073B h073B2 hsuppT h08F3 h0AEC h0AED h0GFD f₁ f₂ hS' hf₁ hfl₁ hf₂ hK
  rw [relPerfLocusSnd, (locus_eq_compl h).1, (locus_eq_compl h).2]

include h312 h312c h62 h67 h32 h08IK h08GK hps hft hpct h08F4 h08FA h08F5 h08FAb hPq h08IN hO hLE
  hGE hGEt hLEt hF hpp h08H4 hN hqs hex hqcO h06 h09M8 h073B h073B2 hsuppT h08F3 h0AEC h0AED
  h0GFD in
/-- **Proposition 12.8** (`prop:relatively_perfect_locus`): let `S'` be a Noetherian algebraic
space, `f_i : Y_i ⟶ S'` proper flat morphisms and `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  Then the collection
of `p ∈ |S'|` such that `L(t'_p)^*K` is relatively perfect over `Y₁^p` (resp. `Y₂^p`) forms an
open subset.  The loci are `relPerfLocusFst`, `relPerfLocusSnd` (for some, equivalently every,
representative `t` of `p`: `relPerfLocusFst_eq_forall`, `relPerfLocusSnd_eq_forall`). -/
theorem proposition_12_8 (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K) :
    IsOpen (relPerfLocusFst f₁ f₂ K) ∧ IsOpen (relPerfLocusSnd f₁ f₂ K) :=
  ⟨isOpen_relPerfLocusFst h312 h312c h62 h67 h32 h08IK h08GK hps hft hpct h08F4 h08FA h08F5 h08FAb
      hPq h08IN hO hLE hGE hGEt hLEt hF hpp h08H4 hZ hN hqs hex hqcO h06 h09M8 h073B h073B2
      hsuppT h08F3 h0AEC h0AED h0GFD f₁ f₂ hS' hf₁ hf₂ hfl₂ hK,
    isOpen_relPerfLocusSnd h312 h312c h62 h67 h32 h08IK h08GK hps hft hpct h08F4 h08FA h08F5 h08FAb
      hPq h08IN hO hLE hGE hGEt hLEt hF hpp h08H4 hZ hN hqs hex hqcO h06 h09M8 h073B h073B2
      hsuppT h08F3 h0AEC h0AED h0GFD f₁ f₂ hS' hf₁ hfl₁ hf₂ hK⟩

end Proposition

end RelativeFM.Spaces.Locus
