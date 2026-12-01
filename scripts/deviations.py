#!/usr/bin/env python3
"""Write results/DEVIATIONS.md: every deviation of the Lean development from the statements
and proofs of LP26 and GL26, collected from the docstrings.

    python3 scripts/deviations.py            write the file
    python3 scripts/deviations.py --check    exit 1 if the file is out of date

The docstrings are the only source.  A deviation is one paragraph (or one list item) of a
docstring that starts with

    Deviation (statement): ...     the Lean statement differs from the paper's
    Deviation (proof): ...         the statement is the paper's, the argument is not
    Deviation (stronger): ...      the Lean statement is more general than the paper's

and runs to the next blank line, list item or `Deviation (`.  It belongs to the first result
named in that docstring in the form `**Lemma 7.4** (`lem:morph_adj`)`, or, for a result without
a TeX label, `**Lemma 12.7**` (keyed by its number, `Lem 12.7`, as in the first column of
COVERAGE.md); papers, numbers and the order of entries come from results/COVERAGE.md.

Replacement LaTeX for the manuscript, where one is offered, is a file of results/deviations/
named after the TeX label with `:` written `__` (for a result without label, its number with
` ` written `_`, e.g. `Lem_12.7`): `<label>.statement.tex` (the statement, as it
would read in the paper) and `<label>.proof.tex` (the proof).  It is copied into the entry.

A comment for the author about the manuscript itself (a wording to settle, a reading that was
chosen), which is not a deviation of the Lean development, is a file `<label>.note.md` of
results/deviations/; it is copied into the entry of that result as "Note for the author", and
the result is listed even if it has no deviation.

Do not edit DEVIATIONS.md by hand: edit the docstring, the .tex or the .note.md file and
regenerate.
"""
import os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DIRS = ('FourierMukai', 'WeakApprox', 'Spaces', 'SpacesVerified')
OUT = os.path.join(ROOT, 'results', 'DEVIATIONS.md')
TEX = os.path.join(ROOT, 'results', 'deviations')
DOC = re.compile(r'/-[-!](.*?)-/', re.S)
RESULT = re.compile(r'\*\*[A-Z][^*]*\*\*\s*\(`([^`]+)`')
ITEM = re.compile(r'Deviation \((statement|proof|stronger)\):\s*(.*?)(?=\n\s*\n|\n\s*[*-] |Deviation \(|\Z)',
                  re.S)
ROW = re.compile(r'^\| ([^|]+?) \| `([^`]+)` \|')
# a row of COVERAGE.md for a result without TeX label: `| Lem 12.7 | | ...`
ROW_NOLABEL = re.compile(r'^\| ((?:Lem|Thm|Prop|Cor|Def|Rmk|Setup) [0-9A-Z.]+) \| +\|')
# a result named without TeX label: `**Lemma 12.7**`
RESULT_NOLABEL = re.compile(
    r'\*\*(Lemma|Theorem|Proposition|Corollary|Definition|Remark|Setup) ([0-9A-Z]+(?:\.[0-9]+)+)\*\*')
ABBREV = {'Lemma': 'Lem', 'Theorem': 'Thm', 'Proposition': 'Prop', 'Corollary': 'Cor',
          'Definition': 'Def', 'Remark': 'Rmk', 'Setup': 'Setup'}


def coverage():
    """label -> (paper, number, position), from COVERAGE.md."""
    out, paper = {}, None
    path = os.path.join(ROOT, 'results', 'COVERAGE.md')
    for i, line in enumerate(open(path, encoding='utf8')):
        if line.startswith('## '):
            paper = 'GL26' if 'GL26' in line else 'LP26' if 'LP26' in line else paper
        m = ROW.match(line)
        if m and paper:
            out.setdefault(m.group(2), (paper, m.group(1), i))
        m = ROW_NOLABEL.match(line)
        if m and paper:
            out.setdefault(m.group(1), (paper, m.group(1), i))
    return out


def stem(label):
    """The file stem of a label (or of the number of a result without label)."""
    return label.replace(':', '__').replace(' ', '_')


def collect():
    """[(label, kind, text, file)], and the files with a deviation attached to no result."""
    found, orphans = [], []
    for d in DIRS:
        for base, _, files in os.walk(os.path.join(ROOT, d)):
            for f in sorted(files):
                if not f.endswith('.lean'):
                    continue
                rel = os.path.relpath(os.path.join(base, f), ROOT)
                for doc in DOC.findall(open(os.path.join(ROOT, rel), encoding='utf8').read()):
                    items = ITEM.findall(doc)
                    if not items:
                        continue
                    m = RESULT.search(doc)
                    if m:
                        key = m.group(1)
                    else:
                        n = RESULT_NOLABEL.search(doc)
                        if not n:
                            orphans.append(rel)
                            continue
                        key = f'{ABBREV[n.group(1)]} {n.group(2)}'
                    for kind, text in items:
                        text = re.sub(r'\s+', ' ', text).strip()
                        if (key, kind, text, rel) not in found:
                            found.append((key, kind, text, rel))
    return found, sorted(set(orphans))


# A heading `## Deviations` followed by an entry in the convention is allowed.
OLD = re.compile(r'^##+ *(?:Deviation|Difference)(?![^\n]*\n\s*(?:[*-] )?Deviation \()'
                 r'|\b(?:Deviations?|Differences?)(?: from [^:\n]*)?:', re.M)


def unconverted():
    """Files whose docstrings still record differences outside the convention."""
    out = []
    for d in DIRS:
        for base, _, files in os.walk(os.path.join(ROOT, d)):
            for f in sorted(files):
                if f.endswith('.lean'):
                    path = os.path.join(base, f)
                    if any(OLD.search(doc) for doc in DOC.findall(open(path, encoding='utf8').read())):
                        out.append(os.path.relpath(path, ROOT))
    return sorted(out)


def latex(label):
    """The replacement LaTeX offered for a label: [(part, text)]."""
    out = []
    for part in ('statement', 'proof'):
        path = os.path.join(TEX, stem(label) + f'.{part}.tex')
        if os.path.exists(path):
            out.append((part, open(path, encoding='utf8').read().rstrip('\n')))
    return out


def notes(cov):
    """The notes for the author: {label: text}, from results/deviations/<label>.note.md."""
    out = {}
    for f in sorted(os.listdir(TEX)) if os.path.isdir(TEX) else []:
        if f.endswith('.note.md'):
            label = next((l for l in cov if stem(l) == f[:-len('.note.md')]), None)
            if label:
                out[label] = open(os.path.join(TEX, f), encoding='utf8').read().strip()
    return out


def render():
    cov, (found, orphans) = coverage(), collect()
    note = notes(cov)
    out = ['# Deviations from the papers', '',
           'Generated by `scripts/deviations.py` from the docstrings and `results/deviations/`; do',
           'not edit by hand.  Every place where a Lean statement or proof differs from GL26 or',
           'LP26: the result and its TeX label, how it differs, and, where offered, LaTeX to paste',
           'into the manuscript.  Kinds: **statement** (the Lean statement differs), **proof** (the',
           'argument differs), **stronger** (the Lean statement is more general).  A result that',
           'is not listed is formalized as stated, by the argument of the paper.  A "Note for the',
           'author" is a comment on the manuscript itself, not a deviation.', '']
    todo = unconverted()
    if todo:
        out += [f'**Being completed**: {len(todo)} files still record differences in free-form',
                'docstring sections that are not yet entries here.', '']
    for paper in ('GL26', 'LP26'):
        labels = sorted({l for l, _, _, _ in found if l in cov and cov[l][0] == paper} |
                        {l for l in note if cov[l][0] == paper}, key=lambda l: cov[l][2])
        out += [f'## {paper}', '']
        if not labels:
            out += ['No deviation recorded.', '']
        for label in labels:
            out += [f'### {cov[label][1]} (`{label}`)' if cov[label][1] != label
                    else f'### {label} (no TeX label)', '']
            for l, kind, text, f in found:
                if l == label:
                    out += [f'* **{kind}** — {text}  (`{f}`)']
            if label in note:
                out += ['', '**Note for the author.**  ' + note[label]]
            out.append('')
            for part, tex in latex(label):
                out += [f'Replacement {part}:', '', '```latex', tex, '```', '']
    bad = sorted({l for l, _, _, _ in found if l not in cov})
    listed = {stem(l) for l, _, _, _ in found} | {stem(l) for l in note}
    stray = sorted(f for f in (os.listdir(TEX) if os.path.isdir(TEX) else [])
                   if f.endswith('.tex') and f.rsplit('.', 2)[0] not in listed)
    return '\n'.join(out), bad, orphans, stray, len(found)


def main():
    text, bad, orphans, stray, n = render()
    for l in bad:
        print(f'deviations: label `{l}` is not in COVERAGE.md')
    for f in orphans:
        print(f'deviations: {f}: a deviation in a docstring that names no result')
    for f in stray:
        print(f'deviations: results/deviations/{f}: no deviation is recorded for its label')
    if '--check' in sys.argv:
        old = open(OUT, encoding='utf8').read() if os.path.exists(OUT) else ''
        sys.exit(1 if old != text or bad or orphans or stray else 0)
    open(OUT, 'w', encoding='utf8').write(text)
    print(f'wrote results/DEVIATIONS.md: {n} deviations')


if __name__ == '__main__':
    main()
