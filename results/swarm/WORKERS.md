# Workers

A worker is a session that carries out one direct task of a wave: a named list of results of
GL26 or LP26 (number and TeX label) with the files it may touch, written as a brief in
`results/swarm/wave<N>/`.  The orchestrator verifies the worker's branch and merges it; a worker
never pushes to `formalization` and opens no pull request.  `CLAUDE.md` holds the rules; where
this file and `CLAUDE.md` disagree, `CLAUDE.md` wins.

## Set-up

1. Read `CLAUDE.md` (the seven verification steps, including non-vacuity), the wave's
   `00-preamble.md`, your brief, `README.md`, `results/STACKS_POLICY.md` and the rows of
   `results/COVERAGE.md` your task concerns.  The manuscripts are in `manuscripts/GL26/` and
   `manuscripts/LP26/`; cite results by number and TeX label.
2. Do not call cloud-environment tools.  The environment's setup script installs the
   toolchain; if `lean` is missing, install it by hand (`elan toolchain install` is refused by
   the proxy):

   ```bash
   [ -x "$HOME/.elan/bin/elan" ] || (curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none)
   python3 -c 'import zstandard' 2>/dev/null || pip install -q zstandard
   V=4.35.0
   mkdir -p ~/.elan/toolchains
   [ -x ~/.elan/toolchains/leanprover--lean4---v$V/bin/lean ] || (curl -sSfL https://releases.lean-lang.org/lean4/v$V/lean-$V-linux.tar.zst | python3 -c 'import sys,zstandard; zstandard.ZstdDecompressor().copy_stream(sys.stdin.buffer, sys.stdout.buffer)' | tar -x -C ~/.elan/toolchains && mv ~/.elan/toolchains/lean-$V-linux ~/.elan/toolchains/leanprover--lean4---v$V)
   export PATH="$HOME/.elan/bin:$PATH"; lean --version; lake exe cache get
   ```

3. AxiomMath sources, for reading:
   `git clone -q --depth 1 --filter=blob:none https://github.com/AxiomMath/Stacks /tmp/axs`, then
   `git -C /tmp/axs checkout -q f56a316ddf7a930906d88b78d6f9a2668cffd0cf` (the pinned commit).
4. After a container restart (`uptime`), restore swap and `sysctl -w vm.max_map_count=262144`
   before building (the session-start hook does both); otherwise imports fail with "failed to
   read file ...olean".  One heavy build at a time.

## AxiomMath

* `Spaces` imports only the AxiomMath modules of `scripts/axiommath/spaces-imports.txt`.  Before
  writing proofs, list the AxiomMath results you need and check that they lie in that closure
  (`python3 -I scripts/axiommath/built.py`; the closure never contains
  `MilnorPatching.Relative`).  If a key one is outside, report at once.
* An AxiomMath theorem outside the closure becomes a tagged input in your task's `Inputs.lean`,
  with the conventions of `Spaces/AxiomMathInputs.lean`: a `def …Input : Prop` whose docstring
  gives the Stacks tag and the full AxiomMath name, and whose statement is AxiomMath's verbatim.
  `SpacesVerified` proves every input.
* `lake build SpacesVerified` needs the full AxiomMath build; only sessions whose brief says so
  run it.
* What Mathlib and AxiomMath lack is proved here, for algebraic spaces, citing its source in the
  docstring; an item from the literature beyond GL26 is named in the report, for the master list
  in `README.md`.  Reuse what exists (`git grep` first); do not redefine.

## Code

* Mathlib's conventions from the start (`CLAUDE.md`, principle 7): descriptive names built from
  the statement, line length 100, module docstrings with the sections *Main definitions*, *Main
  results*, *Implementation notes*, *References*, *Tags*, `variable` blocks and one `section`
  per set of assumptions, no `erw`, no non-terminal `simp`, `simp`/`ext`/`reassoc` attributes
  where Mathlib would put them.  The file header is the four lines of `CLAUDE.md`.
* Each result carries its tag (`@[paper GL26 "label"]`, `FourierMukai/Tags/Attribute.lean`) and
  a docstring beginning with its number and label.
* Linters: `lake build` reports the syntax linters (`linter.style.longLine`,
  `unusedSectionVars`, `linter.flexible`).  The environment linters (`docBlame`,
  `unusedArguments`, `simpNF`, …) do not run in `lake build`: copy the file to the scratchpad,
  append `#lint`, and compile it.  Lake's warning "imports … designed for use with the module
  system" appears on every file and is not a linter finding.
* New modules go into their root import file, with a `#print axioms` line in the library's
  `Audit.lean`; headline results are pinned in the matching `StatementCheck*.lean`.

## Pins and renames

* A pin (`results/statement-baseline*.txt`) records a declaration's full statement:
  `#check @x` prints universe variables as `u_1, u_2, …` in order of declaration, binder names
  are part of the pin, and line breaks move with the length of names.  Do not rename the
  hypotheses of a pinned statement or reorder its universes.
* A rename goes into the task's table `results/swarm/wave<N>/renames-<slug>.tsv`
  (`old<TAB>new`, fully qualified) and is applied with `scripts/apply_renames.py`: on the whole
  tree for qualified names, with `--short` only on your own files (read that diff: a short name
  can denote something else).  The build finds what is left.
* You do not re-record a baseline.  Run the statement check on your branch and
  `python3 scripts/check_renames.py <table> <old> <new>`; commit the new output as a patch if the
  brief asks, and list every changed pin in the report.

## Git

* One branch `wave<N>/<slug>` from the latest `formalization`; touch only the files your brief
  names, plus import lines, audits and `StatementCheck*.lean`.  Do not edit `results/COVERAGE.md`,
  the baselines or `manuscripts/`.
* Commit verified pieces as you go and push with
  `git -c push.negotiate=true push -u origin <branch>`; merge `formalization` before a push that
  touches a baseline.  Nothing unverified or partial is pushed.
* While a build runs, wait for it in the foreground in slices of at most ten minutes: an idle
  session's container can be reclaimed and its background builds die.
* Usage: if your rate-limit status shows `allowed_warning`, finish the current piece, commit,
  push and wait; the orchestrator resumes you after the reset.
* When you finish, keep your build: the next task may come to the same session.

## Report

The final message gives the branch and its last commit, the results (number and label), the
files, the axioms, the outcome of each of the seven verification steps, every changed pin,
every difference from the manuscript that remains (`CLAUDE.md`, hard rule 3), questions for the
maintainer, and open points.  Nothing about accounts, plans or models goes into the repository,
commit messages or reports.
