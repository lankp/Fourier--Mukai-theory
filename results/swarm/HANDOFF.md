# Handoff: what the orchestrator has outside the repository

A new orchestrator session starts in a fresh container and sees only the repository.
Everything the current orchestrator keeps in its scratchpad, its uploads or in background
processes, and that a successor needs, is listed here (CLAUDE.md, "Handoff").  Private items
are never committed; they are passed to the successor by session message.  The manuscripts are
in the repository (`manuscripts/`).

Last updated: 1 December 2026 (every numbered result of GL26 proved; end-to-end verification
passed on `f9422d0`; no task running; next step is the maintainer's manuscript revision).

## Running in the background

| what | where | how to redo it |
|---|---|---|
| two-hourly scheduled task "FM swarm: two-hourly wave check" | fires into the orchestrator session | its prompt is the orchestration loop of `ORCHESTRATOR.md` with the current state; a successor creates its own and deletes this one |
| persistent verifier (`wave13/verified`) and full-build session (`wave14/gl26-lemma515`) | sessions named in `results/SWARM.md`, "State on 1 December 2026" | they keep the full AxiomMath build (`SpacesVerified`, `scripts/verify_all.sh`); never archive the verifier |
| idle workers with a warm `Spaces` build | `results/SWARM.md`, same section | reuse for `Spaces`-side tasks |

## Outside the repository, in the orchestrator's container

| what | where | for a new session |
|---|---|---|
| `.lake` with the `Spaces` closure of AxiomMath built (~6 800 modules) | the working directory | `lake build Spaces` rebuilds it (more than an hour the first time); the full build is not kept here |
| the pushed branch `staging/orchestrator` | origin | unverified merges are built there before `formalization` is fast-forwarded; fetch it with an explicit refspec |
| private material of the maintainer's (one directory, readable only by the orchestrator) | scratchpad | handed over by session message to the new orchestrator, never through the repository |

## Container set-up after a restart

The container restarts often: files survive, but swap, `vm.max_map_count` and running builds do
not.  The session-start hook restores both; otherwise `swapon /home/user/.swapfile` and
`sysctl -w vm.max_map_count=262144` before a build.

**Frozen ref** (29 Nov): the tag `lp26-complete` (a GitHub release, made by the maintainer) at
`04630ee` marks LP26 complete.  The maintainer will split the repository once both papers are
finished.

## Tools

Append-only merge conflicts (`Spaces.lean`, `Audit.lean`): `scripts/swarm/keep_both.py`.
AxiomMath closure check: `scripts/axiommath/built.py`; AxiomMath build: `scripts/axiommath/build.sh`.
