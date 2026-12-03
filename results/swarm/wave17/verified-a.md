# Wave 17, task `verified-a`: Mathlib's conventions, first half of `SpacesVerified/`

Branch `wave17/verified-a`.  Session: the persistent verifier (full AxiomMath build).
Read `00-preamble.md` first.

Files (and only these, plus what the preamble allows):

* `SpacesVerified/Duality/` (42 files);
* the top-level modules `SpacesVerified/<Name>.lean` whose name begins with A to L:
  `Affine`, `AppendixA`, `BaseChange`, `BoxGeneration`, `Coherence`, `CoherenceEtaleLocal`,
  `Conservative`, `Dbcoh`, `Detecting`, `Discharge`, `Duality`, `Dualizable`, `Elliptic`,
  `EllipticFibrationNonVacuity`, `EllipticFibre`, `EllipticFibreCohomology`, `EllipticFibreEnd`,
  `EllipticFibreExtOne`, `EllipticFibreStatements`, `EllipticFieldPoint`, `EllipticNonVacuity`,
  `EllipticSerre`, `FromLemma92`, `InternalHom`, `InternalHomCoherence`, `Kernels`, `LP26`,
  `LP26Inputs`, `Lemma102`, `Lemma36`, `Lemma36Point`, `Lemma39`, `Lemma65`, `Lemma67`,
  `Lemma720Affine`, `Lemma720Charts`, `LocallySmall`.

About 96 declaration names carry a paper number (22 in `LP26.lean`, 21 in `Duality/`), and about
160 lines exceed 100 characters.  `wave17/verified-b` runs in parallel on the other files; both
edit `StatementCheckVerified.lean` and `SpacesVerified/Audit.lean`, so change only the lines of
your own declarations there, and merge `formalization` again before the final push.
