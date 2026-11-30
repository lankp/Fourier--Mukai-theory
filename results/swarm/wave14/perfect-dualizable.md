## Your task: `wave14/perfect-dualizable` (Fable, effort: high; warm worker)

Direct task, week 1 of the December timeline (`results/SWARM.md`): the coherence input of GL26
**Proposition 5.12** (`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`).

1. **Perfect objects are dualizable** in `D_qc(X)` of a qcqs algebraic space, for the monoidal
   structure `Spaces/Mates/Monoidal.lean` `monoidalDqc` (Stacks 0FPT, 0FPV): for `P` perfect, an
   exact pairing `P ⊣ P^∨` with `P^∨ = R𝓗om(P, 𝒪_X)`.  Compare AxiomMath's 08JJ / evaluation maps
   (`sheafHomIsoTensorDualRight`) with the monoidal structure; prove what AxiomMath lacks.
2. Then **Proposition 5.12 (I)**: for `B` perfect, the canonical
   `φ_B : R𝓗om(E, f^×G) ⊗ Lf^*B → R𝓗om(E, f^×(G ⊗ B))` is invertible, as a categorical
   consequence of 1 for the strong monoidal `Lf^*` (`pullQcMonoidal`) and the projection map
   (08IN).  The `gl26-prop512` task (stopped by the weekly limit until Tue 1 Dec) does part (II),
   the reduction from perfect `B` to all `B`; coordinate through the orchestrator, do not edit its
   files.

Check the closure first.  Files: `Spaces/Mates/Dualizable.lean`, `Spaces/QuasiPerfectRest/Prop512Perfect.lean`
(new), import lines, audits.  Seven verification steps; `lake build Spaces`; both statement checks.
