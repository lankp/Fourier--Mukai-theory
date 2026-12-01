# GL26 Theorem 1.7 over algebraic spaces: plan

Target: `Statements.theorem_1_7SpacesStatement` (`Spaces/Elliptic/Statement.lean`). For an elliptic
`X`-fibration `f : Y ⟶ X` (Reminder 11.2, `rem:elliptic_fibration`), `Φ_{𝓘_{Δ_f}}` induces an
autoequivalence of `D^b_coh(Y)` (`thm:elliptic_fibration_autoequivalence`).

Route: GL26's proof, with the fibre statement proved by the spherical-twist argument of
Hernández Ruipérez–López Martín–Sancho de Salas 2009 (RHMS09), Prop 2.16 (arXiv math/0610319v2).
Literature items to be proved here and recorded in README "Also formalized along the way":
Stacks 0FW1 (A6) and the Seidel–Thomas twist theorem (E4).

Status keys: **done** (merged), **elsewhere** (another task), **open**.

## A. The fibre over an algebraically closed field

For each point `p`, take the representative of Reminder 11.2 and base change it to `k̄`. The fibre `C` over `k̄` is a proper
Gorenstein curve with `H⁰(𝒪_C) = k̄`, of genus one, with `ω_C ≅ 𝒪_C`.

| item | content | status | estimate |
|---|---|---|---|
| A1 | `Spec k̄ ⟶ Spec k ⟶ X` represents the same point, `Spec k̄` in the site with no hypothesis on `B` (`Elliptic.Representative.algClosure`, `algClosure_point`, `extend_represents`; Stacks 03BU) | done | — |
| A2 | the base change `Z_K` of the fibre `Z ⟶ Spec k` to a field extension `K` (e.g. `k̄`) is proper, geometrically integral, integral, of dimension 1 and of genus one (`Elliptic.IsGenusOneCurve.of_isPullback`, `isProper_of_isPullback`, `IsGenusOneCurve.isIntegral`; Stacks 0BY9). Remaining: `Z_K` as an algebraic space over `Spec K` (needs A1) | done (scheme level) | — |
| A3 | `H⁰(Z, 𝒪_Z) = k` for `Z` proper geometrically integral (`Elliptic.IsGenusOneCurve.isIso_globalSections`, Stacks 0BUG (7)); applied to `Z_K` by A2 | done (scheme level) | — |
| A4 | `Z` proper (`Elliptic.isProper_of_fibre`, `IsEllipticFibration.exists_fibre`) and Gorenstein (`Elliptic.isGorenstein_of_fibre`, from Stacks 0E19 `isGorensteinAt_pullback_locus`: the Gorenstein locus of a flat morphism locally of finite presentation commutes with arbitrary base change); Gorenstein local rings pass to `Z_K` (`Elliptic.isGorensteinLocalRing_stalk_baseChange`, Stacks 0C03) | done (scheme level) | — |
| A5 | `C` projective (Stacks 0A26; AxiomMath, closure +1 208). Not needed on the twist route | — | — |
| A6 | `ω_C ≅ 𝒪_C` (Stacks 0FW1; not in AxiomMath; AxiomMath's 0E3K, `Quot/C1764Prereq/GenusOneFibreTrivial.lean`, is for genus-one fibres of prestable, i.e. at-worst-nodal, families and is a private lemma; it does not cover the cuspidal fibres that Reminder 11.2 allows, so it is not used): `ω_C` invertible of degree 0 with `h⁰(ω_C) = h¹(𝒪_C) = 1`, and a nonzero section of a degree-0 invertible sheaf on an integral proper curve has no zero | open (literature) | ~400–600 |

Non-vacuity of `IsGenusOneCurve`: in `SpacesVerified`, not in `Spaces` (orchestrator, 1 December 2026); brief in the section "Brief: non-vacuity of `IsGenusOneCurve`" below.

## B. The kernel

| item | content | status | estimate |
|---|---|---|---|
| B1 | `𝓘_{Δ_f} = C_f[-1]` (`Elliptic.diagIdeal`) with its distinguished triangle | done | — |
| B1' | identification of `C_f[-1]` with the ideal sheaf (see "Open item" below) | open | 800–1 200 |
| B2 | `C_f` (hence `𝓘_{Δ_f}`) relatively perfect over both factors (Lemma 11.1, `Elliptic.lemma_11_1`) | done | — |
| B3 | `𝓘_{Δ_f}` in `D^b_coh(Y ×_X Y)` and pseudo-coherent (`Elliptic.dbCoh_diagIdeal`, `Spaces/Elliptic/Coherence.lean`) | done | — |
| B4 | `L(t')^*𝓘_{Δ_f} ≅ 𝓘_{Δ_{f'}}` (Prop 11.4). The Lean statement `Elliptic.proposition_11_4_of` is proved without the affine hypothesis on `t` and without Noetherian `T`, so it applies to field-valued points | done | — |

## C, D. Adjoints and the fibrewise criterion

| item | content | status | estimate |
|---|---|---|---|
| C1 | Prop 9.3 (`prop:right_adjoint_pullback`) and its base change | elsewhere (§9) | — |
| D1 | Thm 10.13 (4) ⇒ (1), equivalence case | elsewhere (§10) | — |
| D2 | hypotheses of 10.13 for `𝓘_{Δ_f}`: `f` flat (part of `Space.IsGorenstein`), proper, `X` Noetherian; B2, B3 | open | ~50 |

## E. The fibre statement (RHMS09 Prop 2.16)

For `C` a proper Gorenstein curve over `k̄` with `H⁰(𝒪_C) = k̄`, `h¹(𝒪_C) = 1` and
`ω_C ≅ 𝒪_C`, `Φ_{𝓘_Δ}` is an autoequivalence of `D^b_coh(C)`. Work over the point `Spec k̄`,
for `C` as an algebraic space (small étale site).

| item | content | status | estimate |
|---|---|---|---|
| E1 | `Φ_{𝓘_Δ} ≅ T_{𝒪_C}[-1]`. The triangle of kernels `𝓘_Δ → 𝒪 → RΔ_*𝒪` gives a triangle of transforms `Φ_{𝓘_Δ} → Φ_𝒪 → Φ_{RΔ_*𝒪} = id` (Lemma 2.25, done). `Φ_𝒪(E) = Rp₂_*Lp₁^*E ≅ RΓ(C, E) ⊗ 𝒪_C` by flat base change over `Spec k̄`. The twist is `Φ_{𝓘_Δ}[1]`, so no functorial cone is needed | open | ~400 |
| E2 | `Hom^•(𝒪_C, 𝒪_C) = H^•(C, 𝒪_C) = k̄ ⊕ k̄[-1]`: `H⁰` from A3; `h¹ = 1` from the genus (comparison of the cohomology of the scheme with that of the space); `Hⁱ = 0` for `i ≥ 2` | open | ~300 |
| E3 | Serre duality on `C` with `ω_C ≅ 𝒪_C`: `Hom(𝒪_C, F) ≅ Hom(F, 𝒪_C[1])^∨` for `F ∈ D^b_coh(C)`. Either from `Spaces/Duality/` (GL26 §2), or from AxiomMath's Serre functor for proper Gorenstein schemes over a field (`Duality/ProperOverField/SerreFunctor.lean`, closure contains `MilnorPatching.Relative`: tagged input) plus a scheme/space comparison | open | ~300–500 |
| E4 | the Seidel–Thomas theorem: the twist along a spherical object is an autoequivalence (abstract, see the target below) | open (literature; separate session) | ~1 500–2 500 |

## Assembly

Theorem 1.7 follows from D1 applied to `K = 𝓘_{Δ_f}` (with D2), from B4 at the representatives of
A1, and from E at the fibres of A. About 200 lines.

## Totals

| block | estimate |
|---|---|
| A6 | ~100 (scheme level, from 0B40 (4) and the duality inputs) + the `π^×` comparison |
| B1' | 800–1 200 |
| D2, assembly | ~250 |
| E1–E3 | ~1 000–1 200 |
| E4 | ~1 500–2 500 |

The critical path is D1 (§10) and E4.

## Open item: identification of `C_f[-1]` with the ideal sheaf

Statement: for `f` separated, `C_f[-1] ≅ (ker(𝒪_{Y ×_X Y} ⟶ (Δ_f)_*𝒪_Y))[0]`, where the map is
the structure map read on unit modules.

Done: the categorical half, `Elliptic.nonempty_shift_obj₃_iso_single_kernel`
(`Spaces/Elliptic/ConeKernel.lean`). If the unit `u : 𝒪 ⟶ R(Δ_f)_*𝒪_Y` is identified, through
`𝒪 ≅ 𝒪[0]` and an isomorphism `R(Δ_f)_*𝒪_Y ≅ ((Δ_f)_*𝒪_Y)[0]`, with `v[0]` for an epimorphism `v`,
then `C_f[-1] ≅ (ker v)[0]`.

Geometric half. Ingredients, all in the `Spaces` closure:
1. `Δ_f` is a closed immersion: `Kernels.isPullback_diagonal_hom`, `hf.1`, base change of closed
   immersions.
2. `(Δ_f)_*` is exact on modules: `Space.preservesFiniteColimits_modulePushforward_of_isClosedImmersion`
   (`Spaces/ClosedImmersionModulePushforwardExact`).
3. The comparison `Q(f_*K) ⟶ Rf_*Q(K)` is invertible when `f_*` is exact. AxiomMath has the
   site-morphism version `Stacks.Cohomology.CompositeAdjunctionUnit.isIso_derivedPushforwardUnit_app_of_exact`;
   the `RingedToposHom` version must be written (~40 lines, same proof).
4. The derived unit is the degreewise unit after the comparisons:
   `Stacks.Cohomology.DerivedPushforward.derivedPullbackPushforwardAdjunction_unit_fac`.
   `pullPushAdj` is `DerivedPullbackOfToposHom.derivedAdjunction`, which is
   `derivedPullbackPushforwardAdjunction f (kFlatLeftDerivedPullback f)`.
5. `Lf^*𝒪[0] ≅ 𝒪[0]` (`derivedPullbackUnitIsoGeneral`) is built from the K-flat comparison
   (`flatPullbackIso`) and `ν = pullbackModulesObjUnitIso`. Its compatibility with the comparison
   of item 4 must be shown.
6. `ν⁻¹ = pullbackUnitStructureMap`: `RingedToposPullbackUnitValue.pullbackModulesObjUnitIso_hom_comp_pullbackUnitStructureMap`.
   The packaged lemma `pullbackModulesObjUnitIso_inv` lives in a module whose closure contains
   `MilnorPatching.Relative`; its proof is three lines. Its transpose is
   `RingedToposHom.unitStructureMap`.
7. Epimorphism: `RingedToposHom.moduleSheafFunctor_map_unitStructureMap` (on underlying sheaves it
   is `fSharpRing`) and `Space.isLocallySurjective_structureSharp` (Stacks 03MB).

Obstacle: AxiomMath has two models of the direct image of modules, and they are related by an
isomorphism, not by definitional equality.
- `Space.modulePushforward` (through `structureSharp`) carries items 2 and 7.
- `RingedToposHom.pushforwardModules` of `smallEtaleRingedToposHom` carries `Rf_*`, items 3, 4 and 6.
The identification needs:
- exactness and epimorphisms transported across the comparison of the two models;
- `fSharpRing` / `structureSharpCommRing` compared with `structureSharp`;
- the compatibility of item 5.
Estimate: 800–1 200 lines.

## E4 target statement (for the separate session)

Abstract, in a `k`-linear pretriangulated category `C` (to be applied to the full triangulated
subcategory `D^b_coh(C)` of `D(𝒪_C)`, with `E = 𝒪_C`, `d = 1`). The functor `G` packages
"`Hom^•(E, F) ⊗ E`" through its universal property, so that no graded tensor product is needed.
For `C = D^b_coh` of the curve, `G = Φ_𝒪` and `T = Φ_{𝓘_Δ}[1]` (E1).

```lean
/-- **Seidel–Thomas** (Duke Math. J. 108 (2001), Prop. 2.10; RHMS09, proof of Prop. 2.16):
the twist along a `d`-spherical object is an autoequivalence. -/
theorem isEquivalence_twist
    {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    (k : Type*) [Field k] [Linear k C]
    (E : C) (d : ℤ)
    -- `E` is `d`-spherical
    (hfin : ∀ (F : C) (n : ℤ), FiniteDimensional k (E ⟶ F⟦n⟧))
    (hE₀ : Module.finrank k (E ⟶ E) = 1) (hEd : Module.finrank k (E ⟶ E⟦d⟧) = 1)
    (hEn : ∀ n : ℤ, n ≠ 0 → n ≠ d → Subsingleton (E ⟶ E⟦n⟧))
    -- Serre duality against `E`, natural in `F`
    (serre : ∀ (F : C) (n : ℤ), (E ⟶ F⟦n⟧) ≃ₗ[k] Module.Dual k (F ⟶ E⟦d - n⟧))
    (serre_natural : ∀ {F F' : C} (φ : F ⟶ F') (n : ℤ) (a : E ⟶ F⟦n⟧) (b : F' ⟶ E⟦d - n⟧),
      serre F' n (a ≫ φ⟦n⟧') b = serre F n a (φ ≫ b))
    -- `G F ⟶ F` is the right `⟨E⟩`-approximation: `G F` lies in the triangulated subcategory
    -- generated by `E`, and `ev` induces bijections on `Hom(E⟦m⟧, -)`
    (G : C ⥤ C) [G.CommShift ℤ] [G.IsTriangulated] (ev : G ⟶ 𝟭 C)
    (hG : ∀ F : C, (ObjectProperty.singleton E).triangulatedClosure (G.obj F))
    (hev : ∀ (F : C) (m : ℤ), Function.Bijective
      (fun a : E⟦m⟧ ⟶ G.obj F => a ≫ ev.app F))
    -- the twist `T F = cone(ev_F)`, as an exact functor with a natural triangle
    (T : C ⥤ C) [T.CommShift ℤ] [T.IsTriangulated]
    (ι : 𝟭 C ⟶ T) (δ : T ⟶ G ⋙ shiftFunctor C (1 : ℤ))
    (hT : ∀ F : C, Triangle.mk (ev.app F) (ι.app F) (δ.app F) ∈ distTriang C) :
    T.IsEquivalence
```

Notes for the separate session:
- The hypotheses are meant to be the minimal abstract interface; adjust them if a step of the
  proof needs more (e.g. adjoints of `T`, or `C` idempotent complete), and report the change.
- `ObjectProperty.singleton` and `triangulatedClosure` stand for whatever Mathlib provides for "the
  smallest triangulated subcategory containing `E`"; check the current names.
- Proof outline (Seidel–Thomas):
  1. `Ω = {E⟦m⟧} ∪ E^⊥` is a spanning class (Serre duality).
  2. `T(E) ≅ E⟦1 - d⟧` (`hE₀`, `hEd`, `hEn`), and `T` is the identity on `E^⊥` (`hev`).
  3. `T` is fully faithful on `Ω`, hence fully faithful (Bridgeland's criterion, also to be proved).
  4. Essential surjectivity: the image contains `Ω`, and the essential image of a fully faithful exact functor containing a spanning class is everything
     (Serre duality).

## Interface between E1/E2 and E4 (settled 1 December 2026; supersedes the earlier version)

E4, `FourierMukai/SphericalTwist/` (`isEquivalence_twist`), is abstract and has no ground field. For a pretriangulated `C`, `E : C`, `d ≠ 0` it assumes:
- `E ≠ 0`;
- every nonzero `t : E ⟶ E` invertible;
- `θ : E ⟶ E⟦d⟧`, nonzero, that generates `Hom(E, E⟦d⟧)` on the left (`hθr`, `g = t ≫ θ`) and on the right (`hθl`, `g = θ ≫ t⟦d⟧'`);
- `Hom(E, E⟦n⟧) = 0` for `n ≠ 0, d`;
- `Hom(E⟦n⟧, F)` finitely generated over `End(E)` (`hfin`) and zero for almost all `n` (`hbdd`);
- `(∀ n, Hom(E⟦n⟧, F) = 0) ⇒ ∀ n, Hom(F, E⟦n⟧) = 0` (`hS`);
- `G` with `ev : G ⟶ 𝟭`, an additive `coev` compatible with `End(E)`, `ev` and naturality, and the universal property `hG`;
- `T` a left adjoint with `ι : 𝟭 ⟶ T`, `δ : T ⟶ G ⋙ ⟦1⟧` and distinguished triangles `G F ⟶ F ⟶ T F ⟶`.

For Theorem 1.7: `C = D^b_coh` of the fibre `h_W` over `k̄` (a space; see "The fibre: space or scheme"), `E = 𝒪`, `d = 1`, `G = Φ_𝒪`, `T = Φ_{𝓘_Δ}[1]`.

| E4 hypothesis | geometric content | where it is proved |
|---|---|---|
| `E ≠ 0`, nonzero endomorphisms invertible | `End(𝒪) = Γ(h_W, 𝒪)` (composition = multiplication), `Γ(h_W, 𝒪) ≃+* Γ(W, 𝒪_W) = k̄` (A3) | Spaces, done for any `X` with `Γ(X, 𝒪)` a field: `Elliptic.isIso_of_ne_zero`, `not_isZero_structureObj` (`EndUnit.lean`). `GlobalFunctionsIsField` of a represented space from `K ≅ Γ(W, 𝒪_W)` (A3): `Elliptic.globalFunctionsIsField_of_isIso` (`FibreGlobalFunctions.lean`), done |
| `θ`, `hθr`, `hθl` | `Hom(𝒪, 𝒪[1]) ≃ H¹`, of dimension 1 over `Γ` (genus 1); `hθl` from `hθr` by centrality of the `Γ(𝒪)`-action on `D(𝒪)`, which commutes with shifts | generation: S2 `Elliptic.StructureExtOneStatement`, SpacesVerified (étale/Zariski comparison); centrality and `hθl` from `hθr`: Spaces, done (`Central.lean`) |
| vanishing for `n ≠ 0, 1` | `Hⁿ(h_W, 𝒪) = 0` for `n ≥ 2` (and `n < 0`) | S1 `Elliptic.StructureExtVanishingStatement`, SpacesVerified |
| `hfin`, `hbdd` | `Hom(𝒪[n], F) ≃ H^{-n}(h_W, F)` (`homStructureObjAddEquiv`, done), finite over `Γ` and bounded for `F ∈ D^b_coh` | S3 `Elliptic.FiniteCohomologyStatement`, SpacesVerified |
| `hS` | Serre duality with `ω ≅ 𝒪` (A6): `RΓ(F) = 0 ⇒ Hom(F, 𝒪[n]) = 0` | S4 `Elliptic.SerreVanishingStatement`, SpacesVerified (`DualizingDegree`, 0C19, 0BY8, 0B40 (4), the `π^×` comparison) |
| `G`, `ev`, `coev`, `hG` | `Φ_𝒪 ≅ Lπ^*Rπ_*`; the objectwise decomposition `Φ_𝒪 F ≅ ⊕ 𝒪[n_i]` along `coev` of a homogeneous basis | twist session (items 5, 6) |
| `T`, right adjoint, `ι`, `δ`, triangles (E1) | the triangle of kernels `𝓘_Δ → 𝒪 → Δ_*𝒪` gives `Φ_{𝓘_Δ} → Φ_𝒪 → id` (Lemma 2.25); right adjoint by Proposition 9.3 and Corollary 9.4 (Lemma 9.2 proved) | Spaces |

S1–S4 are in `Spaces/Elliptic/FibreCohomology.lean`, for `π : C ⟶ Spec K` proper with `IsGenusOneCurve π` (S4 also `IsGorenstein C`), `K` any field, on `schemeSpace U`. `Spaces/Elliptic/FibreCategory.lean` gives every hypothesis on `E` in the exact form of `isEquivalence_twist`, in `C = (DbCoh (schemeSpace U)).FullSubcategory` with `E = dbCohStructureObj (schemeSpace U)`, `d = 1`: `fibre_isIso_of_ne_zero` (`hE₀`), `fibre_exists_generator` (`θ`, `hθ`, `hθr`, `hθl`), `fibre_ext_eq_zero` (`hEn`), `fibre_finite` (`hfin`), `fibre_bounded` (`hbdd`), `fibre_serre` (`hS`). The pretriangulated structure on `C` comes from `Dbcoh.isTriangulated_dbCoh` (`Spaces/Dbcoh/Triangulated.lean`, needs `Tag06UQInput`).

Statements S1–S4 cannot be tagged inputs: the AxiomMath declarations they rest on (`dualizingSheafOverField`, `dualizingComplexOverField`, `representedSmallEtaleModuleEquivalence`) are defined in modules whose closure contains `MilnorPatching.Relative`, so even their statements cannot be imported into `Spaces`. They are stated in Spaces vocabulary, as Hom groups in `D(𝒪_{h_W})`, as `def …Statement : Prop`, and discharged in `SpacesVerified`.

## A1 and the tensor square for 071Q

**A1, `Spec k̄` in the site.**
- No hypothesis on `B` is needed.
- `B.Contains X` is `X.size < B.cutoff`, the cutoff being an uncountable strong limit cardinal.
- AxiomMath's `BigFppfSite.contains_spec_algebraicClosure (B) (hK : B.Contains (Spec (.of K))) : B.Contains (Spec (.of (AlgebraicClosure K)))` (`Spaces/PrimeResidueFieldSite`, in the `Spaces` closure, +1 module) gives `Spec k̄` from the `Spec k` of any representative.
- The representative over `k̄` is the composite `Spec k̄ ⟶ Spec k ⟶ X`. It represents the same point, because points are classes of field-valued points under field extension. Done: `Elliptic.Representative.extend`, `extend_point`, `algClosure` (`Spaces/Elliptic/RepresentativeExtension.lean`).

**Tensor square for 071Q.**
- The 071Q equivalence for a represented space, `Space.representedDualityQuasicoherentDerivedEquivalence T` (`Spaces/RepresentedQuasicoherentDerivedSquare`), is the model comparison `Stacks.Duality.quasiCoherentDerivedCategoryModelEquiv` composed with `representedZariskiQuasicoherentDerivedEquivalence`. The latter is built from the derived pullback `Lε^*` along `ε = representedSchemeRepresentedZariskiRingedToposHom`, the morphism of ringed topoi `(h_T)_ét ⟶ T_Zar`.
- Derived pullback along any morphism of ringed topoi commutes with the derived tensor product. This is AxiomMath's `derivedPullbackTensorIso` (`CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackTensorOfToposHom`, natural in both variables, in the `Spaces` closure, 0 new modules).
- So the tensor square for 071Q is that isomorphism at `f = ε`, transported across the model comparison `StacksDraft.DerivedModel.schemeModulesComparison`. The transport is the step to check: the model comparison must be compatible with the two derived tensor products. The 08GH squares (`representedDerivedPullbackSquareIso` and its pushforward companion) are stated with the same model comparison, so the tensor square would be stated the same way.
- Everything in `Spaces/RepresentedQuasicoherentDerivedSquare` has `MilnorPatching.Relative` in its closure (+3 345 modules), so the 071Q package would enter as tagged inputs.

## A6 on the scheme route: what AxiomMath has

For `C` a proper Gorenstein integral curve over `K` with `H⁰(C, 𝒪_C) = K` and `g = 1`:
- `ω_C` is invertible: `isInvertible_homology_neg_one_of_isGorenstein_of_connectedSpace` (`Curves/GenusCurve/DualizingDegree`).
- `deg ω_C = 2g − 2 = 0`: `invertibleCurveDegree_eq_two_mul_genus_sub_two`, same file, given `h⁰(ω) = g` and `h¹(ω) = 1`, which is duality 0BS2 (5).
- `DualizingDegree` has `MilnorPatching.Relative` in its closure (+4 390), so these enter as tagged inputs.
- In the closure: `Stacks.Duality.isIso_of_epi_structureModule_to_dualizingModule` (`Duality/DualizingModuleEpiFromUnit`, +74): on an integral locally Noetherian scheme, an epimorphism `𝒪 ⟶ ω` onto a dualizing module is an isomorphism.

The last step is in AxiomMath, in the `Spaces` closure: Stacks 0B40 (4), `isTrivial_of_invertibleCurveDegree_nonpos` (`Variety/Curve/SectionDegree`, +967 modules). On an integral proper curve, an invertible module of degree `≤ 0` with a nonzero global section is trivial, and `isIso_unitHomEquiv_symm_of_invertibleCurveDegree_nonpos` says the section itself trivializes it.

So A6 at scheme level is assembled from three pieces, ~100 lines once the inputs are fixed:
- `ω_W` invertible and `deg ω_W = 0`: `DualizingDegree`, MILNOR, tagged inputs.
- a nonzero section of `ω_W`: `h⁰(ω_W) = h¹(𝒪_W) = 1`, duality 0BS2 (5), MILNOR, tagged input.
- 0B40 (4).
A6 on the space side (`π^×𝒪_{Spec K} ≅ 𝒪_C[1]`) additionally needs the one comparison of `π^×` with the scheme's dualizing complex (see "The fibre: space or scheme").

## The fibre: space or scheme (decision for E1/E2, after the E4 statement)

E4's main theorem has no ground field. It needs from the fibre only Hom-group statements in the category where `Φ_{𝓘_Δ}` acts:
- `End(𝒪_C)` is a division ring;
- `Hom(𝒪_C, 𝒪_C[1])` has a two-sided generator, and `Hom(𝒪_C, 𝒪_C[n]) = 0` otherwise;
- the total `Hom(𝒪_C, F[•])` is finite;
- `RΓ(F) = 0 ⇒ Hom(F, 𝒪_C[n]) = 0`;
- `G = Φ_𝒪` with `ev`, `coev` and the universal property;
- `T = Φ_{𝓘_Δ}[1]` with a right adjoint.

So the `K`-linear structure is not needed.

**Choice: treat `C` as the algebraic space `h_W` (the fibre of Theorem 10.13), and transport only the fibre-specific cohomology of `𝒪` from the scheme `W`.**
- The functors `Φ_𝒪`, `Φ_{𝓘_Δ}`, their right adjoints and `f^×` already exist on the space side: `Kernels`, `BaseChangeAdjoints` (Lemma 9.2, Proposition 9.3), `Duality/ProperShriek` (Lemma 2.22). Theorem 10.13 consumes them there.
- Transporting the functors to the scheme would need 071Q, both 08GH squares and the tensor square, all as inputs, plus their compatibilities with the kernels. Transporting Hom groups out of `𝒪` needs much less:
  1. `End(𝒪_C)` as a ring: `Hom(𝒪_C, 𝒪_C) ≃ H⁰(h_W, 𝒪) = Γ(W, 𝒪_W)`. This is `homStructureObjAddEquiv` (done) together with AxiomMath's `globalFunctionsYonedaRingEquiv` (`Spaces/SpacesEtaleChartGlobalFunctions`, in the closure, +141). Compatibility of composition with multiplication is to prove (degree zero, the unit corepresents `Γ`). `Γ(W, 𝒪_W) = K` by A3.
  2. `Hom(𝒪_C, 𝒪_C[n]) ≃ Hⁿ_ét(h_W, 𝒪)`: done (`homStructureObjAddEquiv`).
     - For `n ≥ 2`, vanishing: AxiomMath's `isZero_rightDerived_unit_schemeSpace_iff` (`Hⁿ_ét(h_T, 𝒪) = 0 ↔ Hⁿ_Zar(T, 𝒪_T) = 0`, MILNOR: tagged input) with Zariski 02UZ (`isZero_cohomologyOverField_of_topologicalKrullDim_le`, in the closure).
     - For `n = 1`, a generator over `End(𝒪_C) = K`: the `Γ`-module iso `representedCohomologyAssociatedModuleIsoAlong` (MILNOR: tagged input) with `genus = 1`.
     - The AxiomMath statements at hand are over a base `Spec K` or `Spec A`. Before writing the inputs, check that an `Along` version over the original base `S` is available (`Spaces/RepresentedCohomologyAlongRingMap`). Otherwise the inputs need the base change of the base scheme.
  3. Finiteness of `Hom(𝒪_C, F[•])` for `F ∈ D^b_coh(h_W)`: `Rπ_*F ∈ D^b_coh(Spec K)` by 08GK (`Dbcoh.dbCoh_push_of_isProper`, already used for B3), together with `Hom(𝒪, F[n]) = Hⁿ(RΓ F)`.
  4. `RΓ(F) = 0 ⇒ Hom(F, 𝒪_C[n]) = 0`:
     - Duality on the space side: `π^× ⊣ Rπ_*` (Lemma 2.22, `Spaces/Duality/ProperShriek`) and `π^×𝒪_{Spec K} ≅ 𝒪_C[1]`.
     - The latter is A6 on the space side: the dualizing complex of the Gorenstein genus-one curve is `𝒪[1]`.
     - The scheme-level facts (`ω_W` invertible of degree 0: `DualizingDegree`, MILNOR) plus the degree-zero section argument give `ω_W ≅ 𝒪_W`. They must be compared with `π^×` of the space once. This single comparison is the one place where a 071Q-type input is needed.
- Cost:
  - tagged inputs for the étale/Zariski statements in 2 and for the comparison in 4;
  - no transport of functors;
  - E1 stays on the space side: the triangle of kernels and `Φ_{Δ_*𝒪} = id` (Lemma 2.25, done).

## Brief: non-vacuity of `IsGenusOneCurve` (for `SpacesVerified`)

Target, in `SpacesVerified` (the full AxiomMath build has the files below):

```lean
theorem isGenusOneCurve_nonVacuity :
    ∃ (k : Type) (_ : Field k) (Z : Scheme.{0}) (π : Z ⟶ Spec (.of k)),
      IsProper π ∧ RelativeFM.Spaces.Elliptic.IsGenusOneCurve π
```

Witness: the Weierstrass curve `C : WeierstrassCurve ℚ` with `a₁ = a₂ = a₃ = a₆ = 0`, `a₄ = -1` (`y² = x³ - x`,
`Δ = 64`), `π := ModuliEllipticCurves.Weierstrass.projectionOf C`. Steps (AxiomMath, `StacksFrontier/AlgebraicGeometry/`):
1. `IsUnit C.Δ`: compute `Δ = 64` (`norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, b₄, b₆, b₈]`).
2. Proper: `Weierstrass.isProper_projectionOf` (`Stacks/WeierstrassFamilyProper`).
3. Smooth of relative dimension 1: `Weierstrass.smoothOfRelativeDimension_projectionOf hΔ` (`Stacks/WeierstrassFamilySmooth`).
4. `genus π = 1`: `Weierstrass.genus_projectionOf`; `finrank ℚ (structureSheafCohomology π 0) = 1`:
   `Weierstrass.finrank_structureSheafCohomology_projectionOf_zero` (`Stacks/WeierstrassFamilyFibres`).
5. `H⁰ = k`: `isIso_globalSections_of_finrank_eq_one` (`Curves/GenusZeroPositiveDegree/ProjectiveLineCharacterization`)
   from `finrank ℚ Γ(Z, ⊤) = 1`. The small step: relate `structureSheafCohomology π 0` to `Γ(Z, ⊤)` as `ℚ`-modules
   (`structureSheafCohomologyIsoCohomologyOverField`, `Curves/GenusCurve/CohomologyComparison`, and the degree-zero
   identification of `cohomologyOverField … 0` with global sections, `Variety/EulerChar/Cohomology`).
6. Geometrically normal: `isGeometricallyNormal_of_smooth` (`Variety/Smooth/GeometricallyRegularNormal`).
7. Geometrically integral: Stacks 0FD3, `isIso_globalSections_tfae_geometricallyConnected_irreducible_integral`
   (`Variety/Geometrically/ProperGlobalSections`), item 1 ⇒ item 4, from 2, 5, 6.
8. `topologicalKrullDim Z = 1`: `topologicalKrullDim_eq_of_smoothOfRelativeDimension π 1`
   (`Variety/Curve/SmoothRelativeDimension`), `IrreducibleSpace Z` from 7 (`GeometricallyIntegral.isIntegral_of_subsingleton`).
Estimate ~150 lines.
