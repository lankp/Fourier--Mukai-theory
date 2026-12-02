# Wave 15: preamble (2 December 2026)

Read `CLAUDE.md` first (principle 7 was rewritten on 2 December 2026), then
`results/swarm/ORCHESTRATOR.md`, procedures 15 and 16.  Set-up, toolchain and AxiomMath rules are
those of `results/swarm/archive/wave14/00-preamble.md`.

State: every numbered result of GL26 and LP26 is proved and verified end to end.  The maintainer's
revised GL26 was installed on 2 December 2026 (`manuscripts/GL26/main.tex`): the numbers and TeX
labels are unchanged; statements and proofs changed in many places.  The previous version is
`git show ce8d32e:manuscripts/GL26/main.tex`.

Rules of this wave:

* One branch `wave15/<slug>` from the latest `formalization`; touch only the files your brief
  names (plus import lines, audits, `StatementCheck*.lean`).  No `sorry`, no `axiom`.
* New and edited code follows principle 7 from the start.
* A pin you change is listed in your report (old statement, new statement, reason); you do not
  re-record a baseline.  The orchestrator does, after `scripts/check_renames.py` or after reading.
* Report at the end: results (number + label), files, axioms, the seven verification steps,
  deviations kept and removed, open points.
* Do not call cloud-environment tools.  Nothing about accounts, plans or models goes into the
  repository, commit messages or reports.
