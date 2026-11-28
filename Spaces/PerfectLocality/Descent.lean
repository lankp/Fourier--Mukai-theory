/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.PerfectLocality.Inputs

/-!
# GL26 Lemma 3.7: pullback and faithfully flat descent of pseudo-coherence

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26):

* **Lemma 3.7** (`lem:pseudocoherence_affine_faithfully_flat_cover`): let `f : Y ⟶ X` be a
  morphism of Noetherian algebraic spaces and `E ∈ D_qc(X)`.  If `E` is pseudo-coherent (resp.
  perfect), so is `Lf^*E`; if moreover `f` is faithfully flat, the converse holds.

What is proved here:

* `lemma_3_7_pseudoCoherent`, `lemma_3_7_perf`: the first claim, both readings, for every
  morphism `f` of algebraic spaces and every `E ∈ D(X)` (Stacks 08H4 for spaces, 08H6).
* `lemma_3_7_converse_pseudoCoherent`: the converse for pseudo-coherence, for `f` faithfully
  flat between Noetherian spaces and `E ∈ D_qc(X)`, as in GL26; and
  `isPseudoCoherent_of_isPseudoCoherent_pull`, the same for `f` flat, surjective and
  quasi-compact between any algebraic spaces.
* `lemma_3_7`: the pseudo-coherent reading as an equivalence.

**Not proved: the converse for perfectness** ("`Lf^*E` perfect and `f` faithfully flat ⇒ `E`
perfect").  GL26 reduces to schemes and cites Görtz–Wedhorn, Proposition 22.52.  AxiomMath has
fpqc descent of pseudo-coherence for algebraic spaces (Stacks 0DL1) and of *relative* Tor
amplitude (Stacks 0DL2, over `f⁻¹𝒪_Y`), but no descent of (absolute) perfectness, or of absolute
Tor amplitude, along a faithfully flat morphism of algebraic spaces; it is recorded as open in the
report of `wave12/gl26-perfect-locality`.  A route for Noetherian (quasi-compact) `X`: `E` is
pseudo-coherent by the pseudo-coherent converse, and AxiomMath's Stacks 068V for spaces
(`isPerfect_of_isPseudoCoherent_of_forall_fieldValuedPoint_isZero_homology`) makes it perfect once
the derived fibres of `E` at all field-valued points are bounded in one window `[a, b]`; every
point of `X` lifts to `Y` and the fibres there are those of the perfect `Lf^*E` (Lemma 3.8's
argument), so what is missing is a uniform window for the derived fibres of a perfect object on a
quasi-compact space (from `exists_isGE_smallEtaleDerivedTensor_of_isPerfect` and its upper
analogue through `Ri_*Li^*P ≅ P ⊗^L Ri_*𝒪`, the projection formula of GL26 Lemma 3.3).  GL26 uses
Lemma 3.7 only in its pseudo-coherent reading (Lemma 3.8, and §§6, 10).

## Proof

The first claim is AxiomMath's Stacks 08H4 for algebraic spaces
(`PseudoCoherentPullbackInput`) and 08H6 (`LP26.PerfectPullbackInput`).  For the converse, a
flat surjective quasi-compact `f` is a one-member fpqc covering (`FpqcOfFlatSurjectiveInput`,
Stacks 03MQ); `m`-pseudo-coherence descends along fpqc coverings for objects of `D_QCoh`
(`Tag0DL1Input`, Stacks 0DL1), and pseudo-coherence is `m`-pseudo-coherence for every `m`
(`LP26.Tag08FU2Input`, Stacks 08FU (2)).  For Noetherian `X`, `Y`, the morphism `f` is
quasi-compact because `Y` is quasi-compact and `X` quasi-separated (Stacks 073B,
`LP26.Tag073BInput`).  GL26's proof reduces to schemes through an étale chart and Görtz–Wedhorn
22.52 and then uses Stacks 08FU; AxiomMath's 0DL1 contains that reduction.

## Rendering and differences from GL26

* "Faithfully flat" is flat and surjective (`IsFlatHom f ∧ IsSurjective B S hS f.hom`, Stacks
  03MK, 03ME), as in `Spaces/Conservative/Flat.lean`.  "Pseudo-coherent" is
  `IsPseudoCoherent X` (AxiomMath's pseudo-coherence on the small étale ringed site, Stacks 08FT),
  "perfect" is `Perf X`.
* **Weaker hypotheses than GL26** (so the statements are stronger): the first claim needs neither
  the Noetherian hypotheses nor `E ∈ D_qc(X)`; the converse needs only that `f` be quasi-compact.
  The paper's forms are the special cases `lemma_3_7_*`.

## Assumptions

The tagged AxiomMath inputs `PseudoCoherentPullbackInput`, `Tag0DL1Input`,
`FpqcOfFlatSurjectiveInput` (this directory), `LP26.PerfectPullbackInput`, `LP26.Tag08FU2Input`,
`LP26.Tag073BInput`; nothing else.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.PerfectLocality

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 3.7**, first claim, pseudo-coherent reading
(`lem:pseudocoherence_affine_faithfully_flat_cover`): `Lf^*` preserves pseudo-coherence, for
every morphism `f : Y ⟶ X` of algebraic spaces (Stacks 08H4 for spaces).  GL26 assumes `X`, `Y`
Noetherian and `E ∈ D_qc(X)`; neither is needed. -/
theorem lemma_3_7_pseudoCoherent (h08H4 : PseudoCoherentPullbackInput B S hS)
    {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) {E : D B S hS X} (hE : IsPseudoCoherent X E) :
    IsPseudoCoherent Y ((pull f).obj E) :=
  h08H4 f E hE

/-- **Lemma 3.7**, first claim, perfect reading
(`lem:pseudocoherence_affine_faithfully_flat_cover`): `Lf^*` preserves perfectness, for every
morphism `f : Y ⟶ X` of algebraic spaces (Stacks 08H6).  GL26 assumes `X`, `Y` Noetherian and
`E ∈ D_qc(X)`; neither is needed. -/
theorem lemma_3_7_perf (h08H6 : LP26.PerfectPullbackInput B S hS)
    {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) {E : D B S hS X} (hE : Perf X E) :
    Perf Y ((pull f).obj E) :=
  h08H6 f E hE

variable (h0DL1 : Tag0DL1Input B S hS) (hfpqc : FpqcOfFlatSurjectiveInput B S hS)
  (h08FU : LP26.Tag08FU2Input B S hS)

include h0DL1 hfpqc h08FU in
/-- **Faithfully flat quasi-compact descent of pseudo-coherence**: for `f : Y ⟶ X` flat,
surjective and quasi-compact, and `E ∈ D_qc(X)`, if `Lf^*E` is pseudo-coherent then so is `E`
(Stacks 03MQ, 0DL1, 08FU (2)). -/
theorem isPseudoCoherent_of_isPseudoCoherent_pull {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsFlatHom f) (hs : IsSurjective B S hS f.hom) (hqc : IsQuasiCompact B S hS f.hom)
    (E : D B S hS X) (hE : Dqc X E) (h : IsPseudoCoherent Y ((pull f).obj E)) :
    IsPseudoCoherent X E := by
  have hcov := hfpqc f (I := Unit) hqc hf hs
  refine (h08FU X E).2 fun m => ?_
  exact (h0DL1 (fun _ : Unit => f) hcov E hE m).2 fun _ => (h08FU Y _).1 h m

variable (h08H4 : PseudoCoherentPullbackInput B S hS) (h073B : LP26.Tag073BInput B S hS)

include h0DL1 hfpqc h08FU h073B in
/-- **Lemma 3.7**, converse, pseudo-coherent reading
(`lem:pseudocoherence_affine_faithfully_flat_cover`): for a faithfully flat (flat and surjective)
morphism `f : Y ⟶ X` of Noetherian algebraic spaces and `E ∈ D_qc(X)`, if `Lf^*E` is
pseudo-coherent then so is `E`.  The perfect reading of the converse is not proved (module
docstring). -/
theorem lemma_3_7_converse_pseudoCoherent (hZ : B.Contains (⊤_ Scheme.{u}))
    {X Y : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace hZ X) (hY : IsNoetherianSpace hZ Y)
    (f : Y ⟶ X) (hf : IsFlatHom f) (hs : IsSurjective B S hS f.hom) (E : D B S hS X)
    (hE : Dqc X E) (h : IsPseudoCoherent Y ((pull f).obj E)) : IsPseudoCoherent X E :=
  isPseudoCoherent_of_isPseudoCoherent_pull h0DL1 hfpqc h08FU f hf hs
    (h073B hZ X.2 hX.2.1 hY.1 f.hom) E hE h

include h0DL1 hfpqc h08FU h08H4 h073B in
/-- **Lemma 3.7** (`lem:pseudocoherence_affine_faithfully_flat_cover`), pseudo-coherent reading,
as an equivalence: for a faithfully flat morphism `f : Y ⟶ X` of Noetherian algebraic spaces and
`E ∈ D_qc(X)`, `E` is pseudo-coherent iff `Lf^*E` is. -/
theorem lemma_3_7 (hZ : B.Contains (⊤_ Scheme.{u})) {X Y : AlgebraicSpaces B S hS}
    (hX : IsNoetherianSpace hZ X) (hY : IsNoetherianSpace hZ Y) (f : Y ⟶ X) (hf : IsFlatHom f)
    (hs : IsSurjective B S hS f.hom) (E : D B S hS X) (hE : Dqc X E) :
    IsPseudoCoherent X E ↔ IsPseudoCoherent Y ((pull f).obj E) :=
  ⟨lemma_3_7_pseudoCoherent h08H4 f,
    lemma_3_7_converse_pseudoCoherent h0DL1 hfpqc h08FU h073B hZ hX hY f hf hs E hE⟩

end RelativeFM.Spaces.PerfectLocality
