# Swarm

The state of the work on this repository: who is working on what, and what comes next.  The
rules every session follows are in `CLAUDE.md`; the orchestrator's procedures in
[`swarm/ORCHESTRATOR.md`](swarm/ORCHESTRATOR.md); the workers' guide in
[`swarm/WORKERS.md`](swarm/WORKERS.md).

## State of the formalization

Every numbered result of GL26 and LP26 has a Lean declaration with the statement as printed in
`manuscripts/`, proved along the manuscript's route and tagged (`results/COVERAGE.md`).  The only
row of `results/TODO.md` is GL26's open Question 1.1, which is not a result.  Dependencies:
Mathlib and AxiomMath's Stacks Project only; `SpacesVerified` proves every AxiomMath input of
`Spaces`.  `scripts/verify_all.sh --full` passes (`results/VERIFICATION_RUN.md`), and the CI
runs `scripts/verify_all.sh --ci` on every push that changes Lean code.

`FourierMukai/`, `WeakApprox/` and `Spaces/` follow Mathlib's naming and style conventions;
`SpacesVerified/` is being brought to them (wave 17).

## Wave 17: Mathlib's conventions for `SpacesVerified/`

Briefs in [`swarm/wave17/`](swarm/wave17/).

| task | session | scope |
|---|---|---|
| `verified-a` | `session_0111iGd9FCbVBJSawK1bbwZN` (persistent verifier) | `SpacesVerified/Duality/` and the top-level modules A to L: merged |
| `verified-b` | `session_0111iGd9ceBjn6Kwy76sLfgW` | the other subdirectories, the top-level modules M to Z, two names in `Spaces/QuasiPerfectRest/`: merged |

## Sessions

* `session_0111iGd9FCbVBJSawK1bbwZN`: persistent verifier, full AxiomMath build; never archived.
* `session_0111iGd9ceBjn6Kwy76sLfgW`: full AxiomMath build.
* `session_0111iGd6z8BVNkQUPrFwevgT`: idle, `Spaces` build.

At most six sessions work at once, the verifier included (`CLAUDE.md`, "Usage").

## Next

1. The pilot: public verification pages and tags of GL26 and LP26, and the first release.
2. The textbook (`CLAUDE.md`, "What the project is"), in a new, self-contained repository.
