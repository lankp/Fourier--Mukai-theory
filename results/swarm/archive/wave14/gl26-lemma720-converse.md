## Your task: `wave14/gl26-lemma720-converse` (Opus, effort: high; warm worker)

Goal: **GL26 Lemma 7.20, (1) ⇒ (3)** (`lem:characterize_tor-independence`): for a fibered square of
qcqs algebraic spaces (§7.2; fibered, maintainer 29 Nov), if `ϑ_□ : Lq^*Rp_* → Rp'_*L(q')^*` is
invertible then the square is Tor independent.  (1) ⇔ (2), (3) ⇒ (1), (3) ⇒ (2) are proved
(`Spaces/Mates/BaseChange.lean`, unconditional in `SpacesVerified/Mates.lean`).  AxiomMath has no
converse of 08IR.  Plan (persistent verifier's assessment, 29 Nov), following the manuscript's proof:

1. **Reduction to affine `p`** by étale charts of `Z` and `X`, with Lemmas 7.19 and 7.17 (pasting),
   as in GL26's proof; this part should lie in the `Spaces` closure.
2. **Stalks of `ϑ_□` at `𝒪_X`** at geometric points: AxiomMath's `DerivedPullbackGeometricStalk`
   gives `(Lq^*K)_{z̄'} ≅ K_{z̄} ⊗^L 𝒪_{Z',z̄'}`; the stalk of `Rp_*`, `Rp'_*` for affine `p` is to
   be proved.
3. **From vanishing higher Tor of the stalks to `TorIndependent`** (all pairs of geometric points),
   or to a Tor independent scheme diagram and `torIndependent_of_torIndependent_scheme_diagram`
   (Stacks 08IQ (4) ⇒ (1)).

Check the closure first: steps 2–3 may need modules behind `MilnorPatching.Relative`.  Write in
`Spaces` everything inside the closure (the reduction, the ring-level Tor statements), state the rest
as a precise factorized form, and report what must go to `SpacesVerified` (with the exact AxiomMath
declarations) rather than work around it.  Files: `Spaces/Mates/` (new modules only), import lines,
audits.  Seven verification steps; `lake build Spaces`; both statement checks.
