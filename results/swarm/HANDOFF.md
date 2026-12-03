# Handoff

What the orchestrator keeps outside the repository, and how a successor redoes it.  A new
orchestrator session starts in a fresh container and sees only the repository; private items
are never committed and reach a successor only by session message.

## Running in the background

| what | where | how to redo it |
|---|---|---|
| scheduled task "FM swarm: two-hourly wave check" | fires into the orchestrator session | its prompt is the loop of `ORCHESTRATOR.md` with the current state; a successor creates its own and deletes this one |
| persistent verifier and full-build sessions | named in `results/SWARM.md`, "Sessions" | they keep the full AxiomMath build; the verifier is never archived |
| idle workers with a `Spaces` build | `results/SWARM.md`, "Sessions" | reused for `Spaces` tasks |

## In the orchestrator's container

| what | where | for a new session |
|---|---|---|
| `.lake` with `Spaces` and its AxiomMath closure built | the working directory | `lake build Spaces` rebuilds it (more than an hour the first time) |
| the branch `staging/orchestrator` | origin | merges are prepared and verified there before `formalization` moves forward; fetch it by name |
| the maintainer's private material | the scratchpad | handed over by session message, never through the repository |

## Container

Files survive a container restart; swap, `vm.max_map_count` and running builds do not.  The
session-start hook in `.claude/settings.json` restores swap and `vm.max_map_count`; otherwise run
`swapon /home/user/.swapfile` and `sysctl -w vm.max_map_count=262144` before a build.

## Tools

* `scripts/swarm/verify_branch.sh`: merge a worker's branch locally and run the checks.
* `scripts/swarm/keep_both.py`: resolve append-only conflicts in root import and audit files.
* `scripts/axiommath/built.py`: check the `Spaces` closure; `scripts/axiommath/build.sh`: build
  AxiomMath.
