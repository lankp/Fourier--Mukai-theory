# Task `wave15/paper-tags`: the tag attribute, the registry of sources, the tag script

`CLAUDE.md`, principle 7, "Tags".  Mathlib-only.  Do this before continuing
`wave15/mathlib-prelim` (same session, own branch `wave15/paper-tags`).

1. **Attribute** `@[paper <key> "<label>" ("<part or variant>")?]`, in
   `FourierMukai/Tags/Attribute.lean`, modelled on Mathlib's `Mathlib/Tactic/StacksAttribute.lean`
   (environment extension; the docstring of the declaration is kept with the entry).  A command
   `#paper_tags` (optionally `#paper_tags GL26`) prints key, label, part, declaration name.
   `Spaces`, `SpacesVerified` and `WeakApprox` import the same module.
2. **`sources.toml`** at the root: one table per key with `authors`, `title`, `arxiv`, `doi`,
   `zbmath`, `version`, `tex` (path under `manuscripts/` when present).  Enter GL26, LP26 and
   every source of `README.md`, "Also formalized along the way" (Seidel–Thomas as `ST01`, ...).
3. **`scripts/tags.py`**: reads the output of `#paper_tags` for each built library (a small
   `Tags.lean` per library that imports it and runs the command), the labels and numbers of the
   numbered environments of each registered TeX, and reports: numbered results without a
   primary declaration; tags whose label does not exist; two primary declarations for one tag
   and part.  `--table` writes the table (key, number, label, declarations) that will replace
   the hand-kept part of `results/COVERAGE.md`; do not replace `COVERAGE.md` yourself.
   `--self-test`.
4. Remove `FourierMukai/Index/` (the three alias modules) and tag the declarations instead
   (`SphericalTwist`: `@[paper ST01 "2.10"]`, `"2.9"`).
5. Tag `FourierMukai/SphericalTwist/` and whatever of `FourierMukai/Prelim/` is already in its
   final form; the other directories are tagged by their own tasks.

Verification: the seven steps; `scripts/tags.py --self-test`; `scripts/tags.py` on the built
`FourierMukai` (it will list the untagged results: expected, give the count).
