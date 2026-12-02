/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import SpacesVerified.Duality.Chi
import SpacesVerified.LP26Inputs
import StacksFrontier.AlgebraicGeometry.Spaces.DualityBaseChangePasting

/-!
# GL26 Lemma 2.24 (`lem:neeman189`), the map `σ(f,E,G)` for `f^!`, over algebraic spaces

Guisado Villalgordo–Lank (GL26), **Lemma 2.24** (`lem:neeman189`; Neeman 2023, Theorem 1.8.9),
second half: for `f : Y ⟶ X` in `(Sp/S)_{Noeth,sep,fp}` and `E, G ∈ D_qc(X)` there is a
bifunctorial morphism `σ(f,E,G) : Lf^*E ⊗^L f^!G ⟶ f^!(E ⊗^L G)`, an isomorphism if `E` is
perfect, and an isomorphism if `f` is of finite tor-dimension.

## What is proved

For a Nagata compactification `c : f = p ∘ j` (`j` an open immersion, `p` proper) and
`f^! = Lj^* ∘ p^×` (`Spaces.Duality.upperShriek`, GL26 `sec:duality_functors`, Neeman's
Construction 9.4), `sigma c E G` is the composite (Neeman's construction of `σ` from `χ`)

`Lf^*E ⊗ Lj^*p^×G ≅ Lj^*Lp^*E ⊗ Lj^*p^×G ≅ Lj^*(Lp^*E ⊗ p^×G) ⟶ Lj^*p^×(E ⊗ G)`

of `L(p ∘ j)^* ≅ Lj^* ∘ Lp^*` (Stacks 0D6D, AxiomMath's
`quasicoherentDerivedModulePullbackCompIso`),
the inverse of `Lj^*(A ⊗ B) ≅ Lj^*A ⊗ Lj^*B` (Stacks 07A4, AxiomMath's
`smallEtaleDerivedPullbackTensorIso`) and `Lj^*χ(p,E,G)` (`SpacesVerified/Duality/Chi.lean`).

* `sigmaNat c`, `sigma c E G`, `sigma_naturality`: `σ` and its bifunctoriality;
* `lemma_2_24_sigma`: **`σ(f,E,G)` is an isomorphism if `E` is perfect** (`χ(p,E,G)` is, Stacks
  0E5Q);
* `lemma_2_24_perfect`: the two perfect clauses of Lemma 2.24 together, in the paper's setting.

## Rendering, and what is open

* `f^!` and `σ` are those of the chosen compactification `c`; the statements hold for every
  compactification.  `f^!` itself does not depend on `c` up to isomorphism
  (`SpacesVerified/Duality/Domination.lean`, `nonempty_upperShriek_iso`); the compatibility of
  `σ` with those isomorphisms is not proved.
* **Not formalized: the clause "if `f` is of finite tor-dimension, `σ(f,E,G)` is an
  isomorphism"** (for all `E`; unused in GL26, see `lemma_2_24_perfect`).  It needs that `Lj^*χ(p,E,G)` is invertible when `p` is of finite tor-dimension on
  the open `j(Y)` only (Neeman 2023, Theorem 1.8.9; for schemes Lipman, Theorem 4.9.4), i.e. a
  local form of Stacks 0E5U/0E9U for algebraic spaces, which AxiomMath does not have (its
  `isIso_quasicoherentDerivedCompareWithPullback_app_of_isProper` (0E5U) is global, for `p`
  proper, flat and of finite presentation).  Not stated here.

## Assumptions

None: every input is proved.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Duality

open RelativeFM.Spaces RelativeFM.Spaces.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

/-- **`f^! = Lj^* ∘ p^× : D_qc(X) ⥤ D_qc(Y)`**, unconditionally, for a Nagata compactification
`c : f = p ∘ j` of `f : Y ⟶ X`, `X` quasi-compact and quasi-separated
(`Spaces.Duality.upperShriek` with the inputs proved). -/
abbrev upperShriek {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (c : Compactification f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) :
    (Spaces.Dqc X).FullSubcategory ⥤ (Spaces.Dqc Y).FullSubcategory :=
  Spaces.Duality.upperShriek (tag08FA B S hS) (tag08F4 B S hS) (tag0E55 B S hS)
    (quasiCompactSource B S hS) c hXqc hXqs

/-- `Lj^*(A ⊗^L B) ≅ Lj^*A ⊗^L Lj^*B` on `D_qc`, as bifunctors (Stacks 07A4, AxiomMath's
`smallEtaleDerivedPullbackTensorIso`, restricted to the full subcategories). -/
def pullTensorIso {X Y : AlgebraicSpaces B S hS} (j : Y ⟶ X) :
    Functor.uncurry.obj (tensorQcBi B S hS X) ⋙ pullQc j ≅
      (pullQc j).prod (pullQc j) ⋙ Functor.uncurry.obj (tensorQcBi B S hS Y) :=
  NatIso.ofComponents
    (fun K => ObjectProperty.isoMk _
      ((smallEtaleDerivedPullbackTensorIso j).app (K.1.obj, K.2.obj)))
    (fun {K K'} g => by
      ext
      exact (smallEtaleDerivedPullbackTensorIso j).hom.naturality
        ((g.1.hom, g.2.hom) : ((K.1.obj, K.2.obj) : _ × _) ⟶ (K'.1.obj, K'.2.obj)))

/-- `Lf^* ≅ Lp^* ⋙ Lj^*` on `D_qc` for a compactification `f = p ∘ j` (Stacks 0D6D). -/
def pullQcCompactificationIso {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (c : Compactification f) : pullQc f ≅ pullQc c.p ⋙ pullQc c.j :=
  eqToIso (by rw [c.fac]; rfl) ≪≫ (quasicoherentDerivedModulePullbackCompIso c.j c.p).symm

variable (hZ) in
/-- The proper part `p` of a compactification of `f : Y ⟶ X`, `X` quasi-compact and
quasi-separated, satisfies the hypotheses of Stacks 0E55. -/
theorem pQcqs {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (c : Compactification f) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) : IsQcqsHom hZ c.p :=
  c.isQcqsHom_p (quasiCompactSource B S hS) hXqc hXqs

/-- **`σ` as a natural transformation of bifunctors** `D_qc(X) × D_qc(X) ⥤ D_qc(Y)`, for a
compactification `c : f = p ∘ j`:
`Lf^*E ⊗ Lj^*p^×G ≅ Lj^*Lp^*E ⊗ Lj^*p^×G ≅ Lj^*(Lp^*E ⊗ p^×G) ⟶ Lj^*p^×(E ⊗ G)`. -/
@[paper GL26 "lem:neeman189" "σ, bifunctorial, for X qcqs and any compactification"]
def sigmaNat {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (c : Compactification f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) :
    (pullQc f).prod (upperShriek c hXqc hXqs) ⋙ Functor.uncurry.obj (tensorQcBi B S hS Y) ⟶
      Functor.uncurry.obj (tensorQcBi B S hS X) ⋙ upperShriek c hXqc hXqs :=
  (Functor.isoWhiskerRight (NatIso.prod (pullQcCompactificationIso c) (Iso.refl _)) _).hom ≫
    (Functor.isoWhiskerLeft ((pullQc c.p).prod (upperTimes c.p (pQcqs hZ c hXqc hXqs)))
      (pullTensorIso c.j)).inv ≫
    Functor.whiskerRight (chiNat c.p (pQcqs hZ c hXqc hXqs)) (pullQc c.j)

/-- **The map `σ(f,E,G) : Lf^*E ⊗^L f^!G ⟶ f^!(E ⊗^L G)`** (GL26 `lem:neeman189`) for the
compactification `c : f = p ∘ j` defining `f^!`. -/
def sigma {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (c : Compactification f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (E G : (Spaces.Dqc X).FullSubcategory) :
    ((tensorQcBi B S hS Y).obj ((pullQc f).obj E)).obj ((upperShriek c hXqc hXqs).obj G) ⟶
      (upperShriek c hXqc hXqs).obj (((tensorQcBi B S hS X).obj E).obj G) :=
  (sigmaNat c hXqc hXqs).app (E, G)

/-- **`σ` is bifunctorial** (GL26 `lem:neeman189`): natural in `E` and `G` jointly. -/
theorem sigma_naturality {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (c : Compactification f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    {E E' G G' : (Spaces.Dqc X).FullSubcategory} (h : E ⟶ E') (g : G ⟶ G') :
    ((tensorQcBi B S hS Y).map ((pullQc f).map h)).app ((upperShriek c hXqc hXqs).obj G) ≫
        ((tensorQcBi B S hS Y).obj ((pullQc f).obj E')).map ((upperShriek c hXqc hXqs).map g) ≫
          sigma c hXqc hXqs E' G' =
      sigma c hXqc hXqs E G ≫
        (upperShriek c hXqc hXqs).map (((tensorQcBi B S hS X).map h).app G ≫
          ((tensorQcBi B S hS X).obj E').map g) :=
  (Category.assoc _ _ _).symm.trans ((sigmaNat c hXqc hXqs).naturality (X := (E, G)) (Y := (E', G'))
    (h, g))

/-- **Lemma 2.24, `σ`, perfect clause** (`lem:neeman189`): for a compactification `c : f = p ∘ j`
of `f : Y ⟶ X`, `X` quasi-compact and quasi-separated, and `E, G ∈ D_qc(X)` with `E` perfect,
`σ(f,E,G) : Lf^*E ⊗^L f^!G ⟶ f^!(E ⊗^L G)` is an isomorphism. -/
theorem lemma_2_24_sigma {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (c : Compactification f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (E G : (Spaces.Dqc X).FullSubcategory) (hE : Spaces.Perf X E.obj) :
    IsIso (sigma c hXqc hXqs E G) := by
  have := lemma_2_24_chi c.p (pQcqs hZ c hXqc hXqs) E G hE
  change IsIso (_ ≫ _ ≫ (pullQc c.j).map (chi c.p (pQcqs hZ c hXqc hXqs) E G))
  refine IsIso.comp_isIso' (NatIso.hom_app_isIso _ _)
    (IsIso.comp_isIso' (NatIso.inv_app_isIso _ _) ?_)
  exact Functor.map_isIso _ _

/-- **Lemma 2.24, the perfect clauses, in the paper's setting** (`lem:neeman189`): let
`f : Y ⟶ X` be a 1-morphism of `(Sp/S)_{Noeth,sep,fp}`, `c : f = p ∘ j` a Nagata
compactification defining `f^!`, and `E, G ∈ D_qc(X)`.  If `E` is perfect, the bifunctorial maps
`χ(f,E,G) : Lf^*E ⊗^L f^×G ⟶ f^×(E ⊗^L G)` and `σ(f,E,G) : Lf^*E ⊗^L f^!G ⟶ f^!(E ⊗^L G)` are
isomorphisms.

Deviation (statement): the last clause of Lemma 2.24 (`σ(f,E,G)` invertible for all
`E, G ∈ D_qc(X)` when `f` is of finite tor-dimension) is not formalized.  GL26 does not cite
Lemma 2.24 elsewhere.  The clause seems obtainable from Neeman, arXiv:1406.7599,
Proposition 13.11, through his Theorem 6.10, by the route of
`results/swarm/archive/wave14/gl26-neeman-thm610.md`, which was not pursued. -/
@[paper GL26 "lem:neeman189" "(σ, E perfect)"]
theorem lemma_2_24_perfect {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (hf : IsNoethSepFpHom hZ f) (c : Compactification f) (E G : (Spaces.Dqc X).FullSubcategory)
    (hE : Spaces.Perf X E.obj) :
    IsIso (chi f hf.isQcqsHom E G) ∧
      IsIso (sigma c hf.noetherian_target.1 hf.noetherian_target.2.1 E G) :=
  ⟨lemma_2_24_chi f hf.isQcqsHom E G hE,
    lemma_2_24_sigma c hf.noetherian_target.1 hf.noetherian_target.2.1 E G hE⟩

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.sigma_naturality
#print axioms RelativeFM.SpacesVerified.Duality.lemma_2_24_sigma
#print axioms RelativeFM.SpacesVerified.Duality.lemma_2_24_perfect
