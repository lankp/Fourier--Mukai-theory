# Wave 17, task `verified-b`: Mathlib's conventions, second half of `SpacesVerified/`

Branch `wave17/verified-b`.  Session: the second session that keeps the full AxiomMath build.
Read `00-preamble.md` first.

Files (and only these, plus what the preamble allows):

* the subdirectories `SpacesVerified/BaseChangeAdjoints/`, `DescentAscent/`, `Equivalences/`,
  `PerfectLocus/`, `Reflexive/`;
* the top-level modules `SpacesVerified/<Name>.lean` whose name begins with M to Z:
  `Mates`, `Openness`, `PerfectFibres`, `PerfectLocality`, `Perfectness`, `PointHom`,
  `PointsSupport`, `Properness`, `Proposition312`, `PullbackHom`, `QuasiPerfect`,
  `QuasiPerfectNonVacuity`, `QuasiPerfectRest`, `ReflexiveLocus`, `RelPerfect`, `Section6`,
  `Section6Rest`, `StandardWA`, `Statements`, `Supported`, `Tags`, `Theorem13`, `Theorem17`,
  `Theorem518` (not `Audit.lean`, which both tasks touch);
* `Spaces/QuasiPerfectRest/Proposition516.lean`: the two names `proposition516Statement_of` and
  `proposition516Statement_holds` (the last paper-number names in `Spaces/`; this needs
  `lake build Spaces` and `scripts/check_statements.sh --spaces` as well, with its own
  `check_renames` line against `results/statement-baseline-spaces.txt`).

About 86 declaration names carry a paper number, and about 80 lines exceed 100 characters.
`wave17/verified-a` runs in parallel on the other files; both edit `StatementCheckVerified.lean`
and `SpacesVerified/Audit.lean`, so change only the lines of your own declarations there, and
merge `formalization` again before the final push.
