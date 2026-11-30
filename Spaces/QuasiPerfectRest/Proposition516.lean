/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.QuasiPerfectRest.Proposition512
import Spaces.QuasiPerfectRest.Zero

/-!
# GL26 Proposition 5.16: the reduction to `Rf_*(ν ⊗^L P)`

Guisado Villalgordo–Lank (GL26), §5, **Proposition 5.16** (`prop:ballard_quasi_perfect_involution`):
for `f : Y ⟶ X` proper of Noetherian algebraic spaces and `E ∈ D_qc(Y)` `f`-quasi-perfect and
pseudo-coherent, the canonical morphism

`ν : E ⟶ 𝐑𝓗om(𝐑𝓗om(E, f^×𝒪_X), f^×𝒪_X)`

is an isomorphism.  **Status: conditional** on `Prop516PushStatement` (below).

## The canonical morphism

`bidualNu`: with `ω = f^×𝒪_X` and `M = 𝐑𝓗om(E, ω)`, the morphism corresponding to the identity of
`M` under `Hom(E, 𝐑𝓗om(M, ω)) ≅ Hom(E ⊗ M, ω) ≅ Hom(M ⊗ E, ω) ≅ Hom(M, 𝐑𝓗om(E, ω))` (GL26's
definition: tensor/hom, the switch, tensor/hom).  `𝐑𝓗om` is the internal Hom of `D_qc(Y)`
(`qcHom adjY`, a coherator `adjY` of `Y`, Lemma 2.11), with the adjunction
`- ⊗^L K ⊣ 𝐑𝓗om(K, -)` (`tensorQcRightQcHomAdj`).

## What is proved

GL26's reduction (the last paragraph of its proof): `Rf_*(- ⊗^L P)` reflects isomorphisms of
`D_qc(Y)` for a compact generator `P` (`isIso_of_isIso_pushTensor`: the cone of a morphism whose
image is invertible is sent to zero, hence is zero by Lemma 5.13).  So `ν` is invertible as soon as
`Rf_*(ν ⊗^L P)` is (`proposition_5_16_of`).

## What is open

`Prop516PushStatement`: `Rf_*(ν ⊗^L P)` is invertible for `E` `f`-quasi-perfect and `P` perfect.
GL26 obtains it from two identifications: `ν_E ⊗ P ≅ ν_{E ⊗ P}` (Lemma 2.10 and Stacks 08J9; on
`D_qc`, the dualizability of `P`), and `Rf_*(ν_{E ⊗ P})` composed with the isomorphisms of Lemma 5.9
is the biduality morphism of the perfect object `Rf_*(E ⊗ P)` (Stacks 0A97, 08JJ).  Both are
statements about the closed symmetric monoidal structure of `D_qc` and the adjunctions
`Lf^* ⊣ Rf_* ⊣ f^×`.

## Differences from GL26

The statements here use only that `f` is a morphism of quasi-compact quasi-separated algebraic
spaces (`IsQcqsHom`, `Y` quasi-compact and quasi-separated) and that `E` is `f`-quasi-perfect.
GL26's hypotheses (`f` proper, the spaces Noetherian, `E` pseudo-coherent) and Lemmas 5.15 and
2.21 serve, in its proof, to identify the internal Hom of `D_qc` with the derived sheaf Hom; with
`𝐑𝓗om` the internal Hom of `D_qc` throughout, as here, they are not needed.

## Inputs

AxiomMath theorems only, as tagged inputs already in the tree: those of Lemma 5.13
(`Tag06UQInput`, `SupportTriangulatedInput`, `Tag0AEDInput`, `Tag0GFDInput`, `LP26.Tag09M8Input`,
`LP26.PerfectQcohInput`), Stacks 09IY through `exists_isCompactGeneratorQc` (`Tag0AECInput`),
`Tag08F5Input`, `Tag08FAInput`, `Duality.Tag0E55Input`.

## Non-vacuity

`Prop516PushStatement` is a target.  The other hypotheses hold for `f = 𝟙` on an affine space and
`E = 0` (`lemma_5_10_nonVacuity`, `lemma_5_11_nonVacuity`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.QuasiPerfectRest

open RelativeFM.Spaces RelativeFM.Spaces.Duality RelativeFM.Spaces.BoxGeneration
  RelativeFM.Spaces.Supported

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (h08F5 : Tag08F5Input B S hS) (h08FA : Tag08FAInput B S hS)
  (h0E55 : Tag0E55Input B S hS)

/-! ### The canonical morphism `ν` -/

/-- `𝒪_X` as an object of `D_qc(X)`. -/
def structureQcObj (X : AlgebraicSpaces B S hS) : (Dqc X).FullSubcategory :=
  ⟨Kernels.structureObj X, Kernels.Dqc_structureObj X⟩

section Nu

variable {hZ : B.Contains (⊤_ Scheme.{u})} {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
  (hf : IsQcqsHom hZ f) {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)

/-- `ω = f^×𝒪_X ∈ D_qc(Y)`. -/
def dualizingQc : (Dqc Y).FullSubcategory :=
  (upperTimes h08FA h0E55 f hf).obj (structureQcObj X)

/-- **The canonical morphism of Proposition 5.16** (`prop:ballard_quasi_perfect_involution`)
`ν : E ⟶ 𝐑𝓗om(𝐑𝓗om(E, ω), ω)`, `ω = f^×𝒪_X`: the adjunct, for
`- ⊗^L M ⊣ 𝐑𝓗om(M, -)` with `M = 𝐑𝓗om(E, ω)`, of `E ⊗^L M ≅ M ⊗^L E ⟶ ω` (the symmetry of `⊗^L`
followed by the evaluation, the counit of `- ⊗^L E ⊣ 𝐑𝓗om(E, -)`); i.e. the morphism corresponding
to the identity of `M` under GL26's chain of adjunctions. -/
def bidualNu (E : (Dqc Y).FullSubcategory) :
    E ⟶ (qcHom adjY ((qcHom adjY E).obj (dualizingQc h08FA h0E55 f hf))).obj
      (dualizingQc h08FA h0E55 f hf) :=
  (tensorQcRightQcHomAdj h08F5 adjY ((qcHom adjY E).obj (dualizingQc h08FA h0E55 f hf))).homEquiv
    E (dualizingQc h08FA h0E55 f hf)
    ((braidQc h08F5 E).hom.app _ ≫
      (tensorQcRightQcHomAdj h08F5 adjY E).counit.app (dualizingQc h08FA h0E55 f hf))

end Nu

/-! ### `Rf_*(- ⊗^L P)` reflects isomorphisms -/

section Conservative

variable (h06 : Tag06UQInput B S hS) (hsuppT : SupportTriangulatedInput B S hS)
  (h0AED : Tag0AEDInput B S hS) (h0GFD : Tag0GFDInput B S hS)
  (h09M8 : LP26.Tag09M8Input B S hS) (hPq : LP26.PerfectQcohInput B S hS)

include h06 hsuppT h0AED h0GFD h09M8 hPq in
/-- **`Rf_*(- ⊗^L P)` reflects isomorphisms** (GL26, proof of Proposition 5.16, from Lemma 5.13
`lem:zero_iff_pushforward_zero`): for `f : Y ⟶ X` a morphism of quasi-compact quasi-separated
algebraic spaces and `P` a compact generator of `D_qc(Y)`, a morphism `g` of `D_qc(Y)` is invertible
if `Rf_*(g ⊗^L P)` is.  The cone of `g` is sent to the cone of `Rf_*(g ⊗^L P)`, which is zero, so it
is zero by Lemma 5.13. -/
theorem isIso_of_isIso_pushTensor (hZ : B.Contains (⊤_ Scheme.{u})) {Y X : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    (P : (Dqc Y).FullSubcategory) (hP : IsCompactGeneratorQc (Y := Y) P)
    {A A' : (Dqc Y).FullSubcategory} (g : A ⟶ A')
    (h : IsIso ((tensorQcRight h08F5 P ⋙ pushQc h08FA f hf.qc hf.qs).map g)) : IsIso g := by
  have := Dqc_isTriangulated h06 X
  have := Dqc_isTriangulated h06 Y
  obtain ⟨Z, v, w, hT⟩ := distinguished_cocone_triangle g
  have hΦ := (tensorQcRight h08F5 P ⋙ pushQc h08FA f hf.qc hf.qs).map_distinguished _ hT
  have h₀ : IsZero ((tensorQcRight h08F5 P ⋙ pushQc h08FA f hf.qc hf.qs).obj Z) :=
    (Triangle.isZero₃_iff_isIso₁ _ hΦ).2 h
  have hD : IsZero ((push f).obj (tensorObj Z.obj (qcObj P))) := (Dqc X).ι.map_isZero h₀
  have hZ₀ : IsZero Z := IsZero.of_full_of_faithful_of_isZero (Dqc Y).ι Z
    ((lemma_5_13 h06 hsuppT h0AED h0GFD h09M8 hPq hZ f hf P hP Z.obj Z.property).2 hD)
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 hZ₀

end Conservative

/-! ### Proposition 5.16 from the open step -/

section Main

variable (h06 : Tag06UQInput B S hS) (hsuppT : SupportTriangulatedInput B S hS)
  (h0AEC : Tag0AECInput B S hS) (h0AED : Tag0AEDInput B S hS) (h0GFD : Tag0GFDInput B S hS)
  (h09M8 : LP26.Tag09M8Input B S hS) (hPq : LP26.PerfectQcohInput B S hS)

variable (hZ : B.Contains (⊤_ Scheme.{u})) in
/-- **The open step of Proposition 5.16** (`prop:ballard_quasi_perfect_involution`; statement
only, module docstring): for `f : Y ⟶ X` a morphism of quasi-compact quasi-separated algebraic
spaces, `E ∈ D_qc(Y)` `f`-quasi-perfect and `P ∈ D_qc(Y)` perfect, `Rf_*(ν_E ⊗^L P)` is an
isomorphism.  GL26: `ν_E ⊗ P ≅ ν_{E ⊗ P}`, and `Rf_*(ν_{E ⊗ P})` is, up to the isomorphisms of
Lemma 5.9, the biduality morphism of the perfect object `Rf_*(E ⊗ P)`. -/
def Prop516PushStatement : Prop :=
  ∀ {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)
    (E : (Dqc Y).FullSubcategory) (_hE : IsQuasiPerfect f E.obj)
    (P : (Dqc Y).FullSubcategory) (_hP : Perf Y P.obj),
    IsIso ((tensorQcRight h08F5 P ⋙ pushQc h08FA f hf.qc hf.qs).map
      (bidualNu h08F5 h08FA h0E55 f hf adjY E))

variable {hZ : B.Contains (⊤_ Scheme.{u})} in
include h06 hsuppT h0AEC h0AED h0GFD h09M8 hPq in
/-- **Proposition 5.16** (`prop:ballard_quasi_perfect_involution`), **conditional on
`Prop516PushStatement`**: for `f : Y ⟶ X` a morphism of quasi-compact quasi-separated algebraic
spaces and `E ∈ D_qc(Y)` `f`-quasi-perfect, the canonical morphism
`ν : E ⟶ 𝐑𝓗om(𝐑𝓗om(E, f^×𝒪_X), f^×𝒪_X)` is an isomorphism.  GL26 assumes moreover `f` proper,
the spaces Noetherian and `E` pseudo-coherent (module docstring). -/
theorem proposition_5_16_of (hpush : Prop516PushStatement h08F5 h08FA h0E55 hZ)
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q)
    (E : (Dqc Y).FullSubcategory) (hE : IsQuasiPerfect f E.obj) :
    IsIso (bidualNu h08F5 h08FA h0E55 f hf adjY E) := by
  obtain ⟨P, hP⟩ := exists_isCompactGeneratorQc h06 hsuppT h0AEC h0AED h09M8 Y hf.srcQc hZ
    hf.srcQs
  exact isIso_of_isIso_pushTensor h08F5 h08FA h06 hsuppT h0AED h0GFD h09M8 hPq hZ f hf
    (P : (Dqc Y).FullSubcategory) hP _
    (hpush f hf adjY E hE P ((isCompactAb_iff_perf h09M8 hf.srcQc hf.srcQs P).1
      ((Stacks.isCompactObject_iff_sumUniverse_isCompactAb (P : (Dqc Y).FullSubcategory)).1 hP.1)))

variable (hZ : B.Contains (⊤_ Scheme.{u})) in
/-- **Proposition 5.16** (`prop:ballard_quasi_perfect_involution`), as GL26 states it (statement):
let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces and `E ∈ D_qc(Y)`
`f`-quasi-perfect and pseudo-coherent.  Then the canonical morphism
`ν : E ⟶ 𝐑𝓗om(𝐑𝓗om(E, f^×𝒪_X), f^×𝒪_X)` (`bidualNu`, with the internal Hom of `D_qc(Y)` for any
coherator `adjY`) is an isomorphism.  `hf : IsQcqsHom hZ f` is the argument through which
`f^×` is defined (Stacks 0E55); it follows from GL26's hypotheses. -/
def Proposition516Statement : Prop :=
  ∀ {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    (_hfp : Statements.IsProperHom f) (_hY : Statements.IsNoetherianSpace hZ Y)
    (_hX : Statements.IsNoetherianSpace hZ X) {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory}
    (adjY : (Dqc Y).ι ⊣ Q) (E : (Dqc Y).FullSubcategory) (_hE : IsQuasiPerfect f E.obj)
    (_hEpc : IsPseudoCoherent Y E.obj),
    IsIso (bidualNu h08F5 h08FA h0E55 f hf adjY E)

variable {hZ : B.Contains (⊤_ Scheme.{u})} in
include h06 hsuppT h0AEC h0AED h0GFD h09M8 hPq in
/-- **Proposition 5.16** (`prop:ballard_quasi_perfect_involution`) in GL26's form
(`Proposition516Statement`), **conditional on `Prop516PushStatement`**: the specialization of
`proposition_5_16_of`, which does not use properness, Noetherianity or pseudo-coherence. -/
theorem proposition516Statement_of (hpush : Prop516PushStatement h08F5 h08FA h0E55 hZ) :
    Proposition516Statement h08F5 h08FA h0E55 hZ :=
  fun f hf _ _ _ _ adjY E hE _ =>
    proposition_5_16_of h08F5 h08FA h0E55 h06 hsuppT h0AEC h0AED h0GFD h09M8 hPq hpush f hf adjY E
      hE

end Main

end RelativeFM.Spaces.QuasiPerfectRest
