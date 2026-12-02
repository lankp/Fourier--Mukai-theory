#!/usr/bin/env python3
"""Compare two statement baselines modulo a rename table (CLAUDE.md, principle 7).

    scripts/check_renames.py <table.tsv> <old-baseline> <new-baseline>

The table has one `old<TAB>new` pair of fully qualified names per line (`#` comments allowed).
The old baseline, with every whole identifier `old` replaced by `new`, must equal the new
baseline line by line.  Exit 0 when it does; otherwise print the differing lines and exit 1.
"""
import difflib
import re
import sys


def load_table(path):
    pairs = []
    for line in open(path, encoding="utf-8"):
        line = line.rstrip("\n")
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        old, new = line.split("\t")
        pairs.append((old.strip(), new.strip()))
    return sorted(pairs, key=lambda p: -len(p[0]))


def rename(text, pairs):
    if not pairs:
        return text
    table = dict(pairs)
    ident = r"(?<![\w.'!?])(" + "|".join(re.escape(o) for o, _ in pairs) + r")(?![\w'!?]|\.\w)"
    return re.sub(ident, lambda m: table[m.group(1)], text)


def main(argv):
    if len(argv) != 4:
        print(__doc__)
        return 2
    pairs = load_table(argv[1])
    old = rename(open(argv[2], encoding="utf-8").read(), pairs).splitlines()
    new = open(argv[3], encoding="utf-8").read().splitlines()
    if sorted(old) == sorted(new):
        print(f"check_renames: baselines agree modulo {len(pairs)} rename(s)")
        return 0
    diff = [d for d in difflib.unified_diff(sorted(old), sorted(new), "old (renamed)", "new",
                                            lineterm="", n=0)]
    print("\n".join(diff))
    print(f"check_renames: baselines DIFFER modulo {len(pairs)} rename(s)")
    return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
