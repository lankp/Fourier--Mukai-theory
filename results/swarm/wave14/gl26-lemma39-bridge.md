## Task: `gl26-lemma39-bridge` (SpacesVerified; persistent verifier; Opus, effort high)

Goal: GL26 **Lemma 3.9** (`lem:pullback_is_perfect_iff_closed_pt`) over algebraic spaces,
unconditionally, in a new module `SpacesVerified/Lemma39.lean`, and with it the two closed-point
variants of **Proposition 3.12** (`prop:perfectness`) ⇒ (1) (the open part of the COVERAGE row).

Statement (GL26): `X` quasi-compact quasi-separated, `p ∈ |X|` closed, `E ∈ D^b_qc(X)`
pseudo-coherent.  Equivalent:
(1) `Li^*E ∈ D^b_coh(k)` for some representative `i : Spec k → X` of `p`;
(2) `Lt^*E ∈ D^b_coh(L)` for every representative `t : Spec L → X` of every generalization `q`
    of `p`.
In the tree: `DbCoh` of the pullback along a `Representative`, as in
`Spaces/PerfectLocality/Representatives.lean` (`lemma_3_8`, `dbCoh_pull_iff_isBounded`).

**Maintainer's decision (29 November 2026):** follow GL26's own argument, steps 1–7 below, not a
variant.  The docstring should say that the closedness of `p` is not used by the argument
((2) ⇒ (1) is trivial and (1) ⇒ (2) holds for every `p`); closedness matters only in
Proposition 3.12.

## Steps (GL26's proof), with the AxiomMath declarations

1. **Étale presentation** `s : U → X`, `U = h_{Spec A}` affine (`X` quasi-compact):
   `AlgebraicGeometry.Space.exists_specFppfOver_surjective_etale_chart`.
2. **Specialization over `p ⇝ q`** (Stacks 03JX, 03K2): points `u, v ∈ U` with `s(u) = p`,
   `s(v) = q` and `v ⇝ u` (`v` a generalization of `u`, i.e. `v ⊆ u` as primes of `A`).
   AxiomMath: `generalizingMap_pointsMap_of_isDecentSpace` (`Spaces/RelativeDimensionFunction`;
   `X` quasi-separated ⇒ decent, Stacks 03I7: locate the AxiomMath declaration) with
   `GeneralizingMap.exists_specializes_lift` (`Spaces/InducedDimensionAntitone`), applied to the
   surjective `|U| → |X|`; `pointsEquivScheme` identifies `|U|` with `Spec A`.
3. **Lemma 3.8** (in the tree, `PerfectLocality.lemma_3_8`, unconditional in `SpacesVerified`):
   from (1), `L(s ∘ s_u ∘ i_u)^*E ∈ D^b_coh(κ(u))`, where
   `Spec κ(u) --i_u--> Spec 𝒪_{U,u} = Spec A_u --s_u--> U`; then `dbCoh_pull_iff_isBounded`
   turns this into boundedness.
4. **`L(s ∘ s_u)^*E ∈ Perf(𝒪_{U,u})`** (Stacks 068W, 08HG).  This is the step that needs a
   comparison on `Spec 𝒪_{U,u}`, which is not étale over `X`:
   * `Spec A_u` is in the site: `BigFppfSite.contains_spec_localization`
     (`Quot/EtaleLocalContractionNoetherian`), with the map to `U` from `Spec (A → A_u)`
     (`specFppfOverMap`, as in `AmplitudeFieldPoints.lean`).
   * **Comparison to prove**: for `K := RΓ(U, s^*E)` (`representedAffineDerivedSections`, a
     pseudo-coherent object of `D(A)`; pseudo-coherence on the chart:
     `Spaces/PseudoCoherent/AffineChartModel` (`exists_isBoundedAboveFiniteFree_etaleModulePullback_iso`)
     or `AffineQuasicoherentDerivedEquivalence` with the counit iso),
     `L(s ∘ s_u)^*E ≅ Φ_{A_u}(K ⊗ᴸ_A A_u)` on the space `h_{Spec A_u}`:
     `smallEtaleDerivedModulePullbackCompIso` followed by `representedAffineDerivedBaseChangeIso`
     (`AffineQuasicoherentDerivedBaseChange`) along `A → A_u` (or
     `nonempty_smallEtaleDerivedModulePullback_chartModel_iso` of
     `PseudoCoherent/AffineChartModelBaseChange` for a bounded-above finite free model).
   * **The algebra of 068W**: `K_u := K ⊗ᴸ_A A_u` is pseudo-coherent
     (`StacksDraft.PseudoCoherence.isPseudoCoherent_totalDerivedExtensionScalars_obj`) and bounded
     below (`E` bounded, `A → A_u` flat: `RingTheory.TorIndependence.flatDerivedHomologyIso`); its
     fibre at the maximal ideal is `K ⊗ᴸ_A κ(u)` (composition `totalDerivedExtensionScalarsComp`),
     bounded by step 3 and the comparison of step 3 of the 2.9 bridge.  Then
     `StacksDraft.Perfect.isPerfect_iff_isPerfect_at_primes_of_isBoundedBelow_and_stalkwise_criteria`
     (068W, `Homology/Perfect/Local`) gives `IsPerfect K_u` (`A_u` has one maximal ideal; use the
     clauses `perfectAtMaximals ↔ fibreVanishesBelowAtMaximals`,
     `perfectAtPrimes ↔ perfectAtMaximals` and the bounded-below clause).
   * **Back to the space** (for the statement `∈ Perf(𝒪_{U,u})` as written):
     `isPerfect_representedAffineDerivedAssociated_obj` (`AffineQuasicoherentDerivedPerfect`):
     `Φ_{A_u}` of a perfect object is perfect.
5. **`σ : Spec 𝒪_{U,v} → Spec 𝒪_{U,u}`** (`v ⊆ u`, so `A_u → A_v` is a localization):
   `L(s ∘ s_u ∘ σ)^*E ∈ Perf(𝒪_{U,v})`: perfectness is preserved by derived pullback
   (`LP26.PerfectPullbackInput`'s AxiomMath theorem, or algebraically
   `StacksDraft.Perfect.isPerfect_derivedExtensionScalars` on `K_u`, with the comparison of
   step 4 along `A_u → A_v`).
6. **Fibre at `v`**: `L(s ∘ s_u ∘ σ ∘ i_v)^*E ∈ D^b_coh(κ(v))`: a perfect object over a field
   is bounded with finite-dimensional cohomology (perfect ⇒ pseudo-coherent and bounded;
   `isPerfect_derivedExtensionScalars` to `κ(v)`, then `dbCoh_pull_iff_isBounded`).  Note
   `s_u ∘ σ ∘ i_v` is the canonical `Spec κ(v) → U` (equality of morphisms of affine schemes:
   the ring maps `A → A_u → A_v → κ(v)` and `A → κ(v)` agree).
7. **Lemma 3.8 again**: `s ∘ s_u ∘ σ ∘ i_v` represents `q`, so (2) holds for every
   representative `t` of `q` (`lemma_3_8`).

## Then Proposition 3.12

The closed-point variants (`FibreBoundedClosed`, `FibreBoundedSomeClosed` in
`Spaces/Perfectness/Proposition.lean`) ⇒ (4) `FibreBounded`: every `q ∈ |X|` specializes to a
closed point `p` (GL26 Remark `rmk:topological_fact_for_stacks`: Stacks 03I7 decent, 03K3
Kolmogorov, 005E closed points of quasi-compact Kolmogorov spaces; locate the AxiomMath
declarations), and Lemma 3.9 at `p` gives (2) at `q`.  Then (4) ⇒ (1) is in the tree.

## Deliverables

`SpacesVerified/Lemma39.lean` with `lemma_3_9_unconditional` (statement as above, docstring with
the closedness remark) and the closed-point variants of Proposition 3.12 ⇒ (1), their
`#print axioms`, the seven verification steps with the full `SpacesVerified` build; COVERAGE rows
of Lem 3.9 (`lem:pullback_is_perfect_iff_closed_pt`) and Prop 3.12 (`prop:perfectness`) updated by
the orchestrator.
