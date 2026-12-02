## Your task: `wave14/gl26-points-nakayama` (Opus, effort: high; next free slot)

Goal: the two open point-wise results, over algebraic spaces (AxiomMath theorems as tagged inputs
only; anything outside the `Spaces` closure goes to `SpacesVerified`).  In order:

1. **Lemma 2.9** (`lem:support_is_cohomological_for_finite_type_cohomology`), the support equality
   `Supp(E) = {p : Li^*E ≠ 0}` for Noetherian `X` and `E ∈ D_qc(X)` with coherent cohomology
   (`Points.lemma_2_9Statement`; the independence clause is proved).  Missing ingredient: a derived
   Nakayama lemma for complexes with coherent, possibly unbounded-above cohomology (GL26 cites
   ILN Lemma A.1); AxiomMath has it only for pseudo-coherent complexes (068U, 068V).  Suggested
   route (prelim-points worker): over a Noetherian local ring, `K(x₁..xₙ) ⊗ E = 0` forces `E = 0`
   by Nakayama on each finitely generated `Hⁱ`; then étale-locally on `X`.  Prove it, do not assume
   ILN.
2. **Lemma 3.9** (`lem:pullback_is_perfect_iff_closed_pt`), and with it the closed-point variants
   of Proposition 3.12 ⇒ (1).  Wave 12 found no route inside AxiomMath (the paper's route uses
   derived fibres at non-closed points of a localization; 0D1Y needs finite-dimensional fibre
   cohomology).  First write out the manuscript's proof step by step against what the tree and
   AxiomMath have; if a step needs a derivation, send the precise question to the orchestrator.

Reuse `Spaces/Points/`, `Spaces/Perfectness/`, `Spaces/PerfectLocality/`.  Files: `Spaces/Points/`
(new modules), `Spaces/Perfectness/` (new modules only), import lines, audits.  Check the closure
first.  Seven verification steps; `lake build Spaces`; both statement checks.

**Maintainer (29 Nov):** Lemma 3.9 follows GL26's argument as written (068W/08HG, localization at
`𝒪_{U,u}`, then `σ` to `𝒪_{U,v}`), not the 0BYP variant.  The chart bridges for 2.9 and 3.9 are
done in `SpacesVerified` by the persistent verifier, from briefs this task writes.
