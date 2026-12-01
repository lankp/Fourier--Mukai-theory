#!/usr/bin/env bash
# End-to-end verification of the repository (results/VERIFICATION.md, "End-to-end run").
#
#   scripts/verify_all.sh                 everything; needs the full AxiomMath build
#   scripts/verify_all.sh --spaces-only   the same without FourierMukai, WeakApprox and
#                                         SpacesVerified (steps 2-4 for Spaces only)
#
# Writes results/VERIFICATION_RUN.md (PASS/FAIL per step) and keeps the logs in $LOGDIR
# (default: a fresh temporary directory).  Exit 1 if any step fails.
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
FULL=1; MODE=""; [ "${1:-}" = "--spaces-only" ] && { FULL=0; MODE=" --spaces-only"; }
LOGDIR="${LOGDIR:-$(mktemp -d)}"; mkdir -p "$LOGDIR"
REPORT=results/VERIFICATION_RUN.md
OK='(propext|Classical\.choice|Quot\.sound)'
declare -a ROWS; FAILED=0
row() { ROWS+=("| $1 | $2 | $3 |"); [ "$2" = FAIL ] && FAILED=1; echo "== step $1: $2 — $3"; }

# Flattened `#print axioms` lines of a Lean output: one "'decl' depends on axioms: [...]" per line.
axiom_lines() { tr '\n' ' ' < "$1" | grep -oE "'[^[]+' depends on axioms: \[[^]]*\]"; }
# Number of audited declarations whose axioms leave the allowed three (or include sorryAx).
bad_axioms() {
  axiom_lines "$1" | grep -vE "\[$OK(, *$OK)*\]$" | wc -l
}

# The report is rewritten at the end; it exists from the start so that check_docs (step 7)
# finds the path VERIFICATION.md names.
COMMIT=$(git rev-parse HEAD); DIRTY=$(git status --porcelain --untracked-files=no | wc -l)
echo "# Verification run (in progress)" > "$REPORT"

# 1. Commit, toolchain and dependency revisions.
{
  echo "commit $COMMIT (tracked files modified: $DIRTY)"
  echo "date $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "lean-toolchain $(cat lean-toolchain)"; lean --version; lake --version
  python3 -c 'import json; [print(p["name"], p["rev"]) for p in json.load(open("lake-manifest.json"))["packages"]]'
} > "$LOGDIR/1-revisions.txt" 2>&1
STACKS=$(grep '^Stacks ' "$LOGDIR/1-revisions.txt" | cut -d' ' -f2)
row 1 PASS "commit \`${COMMIT:0:7}\`, $(cat lean-toolchain), Stacks \`${STACKS:0:7}\`, $DIRTY modified file(s)"

# 2. Build from scratch.  Removed: this repository's build outputs (.lake/build: oleans, ileans,
# traces, IR of FourierMukai, WeakApprox, StatementCheck, Spaces, SpacesVerified; with
# --spaces-only only those of Spaces).  Reused: .lake/packages (Mathlib's oleans from
# `lake exe cache get`, AxiomMath's oleans built by Lake from the pinned revision; Lake rebuilds
# any whose trace does not match).
if [ $FULL = 1 ]; then
  rm -rf .lake/build; TARGETS="FourierMukai WeakApprox StatementCheck Spaces SpacesVerified"
  lake exe cache get > "$LOGDIR/2-cache.log" 2>&1
else
  rm -rf .lake/build/lib/lean/Spaces .lake/build/lib/lean/Spaces.* .lake/build/ir/Spaces .lake/build/ir/Spaces.*
  TARGETS="Spaces"
fi
STATUS=PASS; NOTE=""
for t in $TARGETS; do
  lake build "$t" > "$LOGDIR/2-build-$t.log" 2>&1; e=$?
  errs=$(grep -cE '^error' "$LOGDIR/2-build-$t.log")
  [ $e -ne 0 ] || [ "$errs" -ne 0 ] && STATUS=FAIL
  NOTE="$NOTE $t: exit $e, $errs error(s), $(grep -oE '[0-9]+ jobs' "$LOGDIR/2-build-$t.log" | tail -1);"
done
row 2 $STATUS "$(echo ${NOTE%;})"

# 4 (run before 3, whose pins it elaborates). Statement baselines regenerated into $LOGDIR.
STATUS=PASS; NOTE=""
for mode in "" --spaces --verified; do
  [ $FULL = 0 ] && [ "$mode" != --spaces ] && continue
  if TMPDIR="$LOGDIR" scripts/check_statements.sh $mode > "$LOGDIR/4-statements$mode.log" 2>&1; then
    NOTE="$NOTE ${mode:-default}: identical;"
  else STATUS=FAIL; NOTE="$NOTE ${mode:-default}: DIFFERS;"; fi
done

# 3. Axiom audits: FourierMukai/Audit.lean, Spaces/Audit.lean, the SpacesVerified pins.
AUDITS="Spaces/Audit.lean"; [ $FULL = 1 ] && AUDITS="FourierMukai/Audit.lean $AUDITS"
S3=PASS; N3=""
for f in $AUDITS; do
  out="$LOGDIR/3-$(basename "$(dirname "$f")").out"
  lake env lean "$f" > "$out" 2>&1 || S3=FAIL
  n=$(axiom_lines "$out" | wc -l); b=$(bad_axioms "$out"); s=$(grep -c sorryAx "$out")
  [ "$b" -ne 0 ] || [ "$s" -ne 0 ] || grep -q ': error' "$out" && S3=FAIL
  N3="$N3 $f: $n declarations, $b outside the three axioms, $s sorryAx;"
done
if [ $FULL = 1 ]; then
  out="$LOGDIR/statement-check-StatementCheckVerified.out"
  n=$(axiom_lines "$out" | wc -l); b=$(bad_axioms "$out"); s=$(grep -c sorryAx "$out")
  [ "$b" -ne 0 ] || [ "$s" -ne 0 ] && S3=FAIL
  N3="$N3 SpacesVerified pins: $n declarations, $b outside the three axioms, $s sorryAx;"
fi
row 3 $S3 "$(echo ${N3%;})"
row 4 $STATUS "$(echo ${NOTE%;})"

# 5. Forbidden constructs in the sources.
python3 -I -B scripts/verify_sources.py scan > "$LOGDIR/5-scan.txt" 2>&1 && S=PASS || S=FAIL
row 5 $S "$(tail -1 "$LOGDIR/5-scan.txt")"

# 6. Inputs and statements of Spaces: proved, or listed as open.
python3 -I -B scripts/verify_sources.py inputs > "$LOGDIR/6-inputs.txt" 2>&1 && S=PASS || S=FAIL
row 6 $S "$(tail -1 "$LOGDIR/6-inputs.txt")"

# 7. Generated documents up to date.
S=PASS; N=""
for c in "check_docs.py" "progress.py --check" "deviations.py --check"; do
  if python3 -I -B scripts/$c > "$LOGDIR/7-${c%% *}.txt" 2>&1; then N="$N ${c%% *}: ok;"
  else S=FAIL; N="$N ${c%% *}: FAIL;"; fi
done
git diff --quiet -- results/TODO.md && N="$N todo.py: ok" || { S=FAIL; N="$N todo.py: TODO.md regenerated, differs"; }
row 7 $S "$(echo $N)"

# 8. Report.
{
  echo "# Verification run"
  echo
  echo "Written by \`scripts/verify_all.sh$MODE\`; do not edit by hand."
  echo "Procedure: [\`VERIFICATION.md\`](VERIFICATION.md), \"End-to-end run\"."
  echo
  echo "Commit \`$COMMIT\`, $(grep '^date' "$LOGDIR/1-revisions.txt" | cut -d' ' -f2)."
  [ $FULL = 0 ] && echo "Partial run (\`--spaces-only\`): FourierMukai, WeakApprox and SpacesVerified not built or audited."
  echo
  echo "| step | result | details |"
  echo "|---|---|---|"
  printf '%s\n' "${ROWS[@]}"
  echo
  echo "## Revisions"
  echo; echo '```'; cat "$LOGDIR/1-revisions.txt"; echo '```'
  echo
  echo "## Open inputs and statements (step 6)"
  echo; echo '```'; sed -n '/^## open/,$p' "$LOGDIR/6-inputs.txt"; echo '```'
} > "$REPORT"
echo "verify_all: $([ $FAILED = 0 ] && echo PASS || echo FAIL); report $REPORT, logs $LOGDIR"
exit $FAILED
