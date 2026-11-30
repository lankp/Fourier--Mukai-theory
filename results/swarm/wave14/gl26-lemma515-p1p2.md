## Your task: `wave14/gl26-lemma515-p1p2` (Fable, effort: high; warm worker)

Two pieces of the Lemma 5.15 plan (`results/swarm/wave14/gl26-lemma515-plan.md`), in parallel with
the `gl26-lemma515` session, which does P3–P5:

* **P1, Stacks 07UB for algebraic spaces**: coherence (pseudo-coherence with coherent cohomology on
  a Noetherian space; `Spaces/Dbcoh/Coherent.lean`, 08IK) is étale-local: `E ∈ D_qc(Y)` is in
  `D^+_coh` (resp. `D^b_coh`) iff its pullback along an étale surjection from an affine scheme is.
* **P2 (a)**: a projective compactification of a finite-type morphism between affine Noetherian
  schemes, as represented algebraic spaces: an open immersion into a scheme proper over the
  target (projective closure in `ℙⁿ`), in the form `Compactification` of `Spaces/Duality/` expects.

Read the plan file for the exact statements the lemma515 session needs, and coordinate through me
if a statement must change.  Check the closure first (P2 may need AxiomMath's projective-space
modules; report at once if they are outside it).  Files: `Spaces/Coherence/` (P1),
`Spaces/Duality/Projective.lean` or `SpacesVerified/Duality/Projective.lean` (P2, wherever the
closure allows), import lines, audits.  Seven verification steps.
