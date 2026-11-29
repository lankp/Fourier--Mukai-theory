## Your task: `wave14/gl26-mates-spaces` (Fable, effort: high; warm worker, same session)

Continues `wave13/gl26-mates-geometry` (merged).  On a new branch `wave14/gl26-mates-spaces` from
the latest `origin/formalization`, in order, committing each verified piece:

1. **Lemma 10.2** (`lem:integral_transform_is_morphism_of_adjoints`) over algebraic spaces: the
   abstract `FMCube.lemma_10_2` (`mateEquiv (adj t₁) (adj t₂) α^K = β^K`) for the cube of algebraic
   spaces of `Spaces/BaseChange/Cube.lean`, with Lemmas 6.11 and 10.1 (proved there, unconditional
   in `SpacesVerified/BaseChange.lean`) and Lemma 7.4.  Statements as in the manuscript, with the
   cube hypotheses already used for 6.11 and 10.1.
2. **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), the parts left open: Δ-compatibility of
   `d_{f,g}`, `c_{f,g}` (prove that the 0D6D/0D6E isomorphisms commute with shifts), then the
   monoidal part as far as the `Spaces` closure allows; anything outside it is reported for
   `SpacesVerified` with the exact AxiomMath modules.

The maintainer has been asked whether Lemmas 7.19 and 7.20 should assume the square fibered
(your counterexample); keep the fibered statements until an answer arrives.  Files:
`Spaces/Mates/` (new modules), `Spaces/BaseChange/` (new modules only; do not edit `Cube.lean`),
import lines and audits.  Check the closure first.  Seven verification steps; `lake build Spaces`;
both statement checks.  No `lake build SpacesVerified`.
