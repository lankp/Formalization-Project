#!/usr/bin/env python3
"""The texts of `library/` point to what exists: docstrings, module docstrings and comments.

    scripts/check_texts.py [--packages DIR] [--lean DIR] [--update] [FILE …]     exit 1 on a finding above the baseline
    scripts/check_texts.py --list [FILE …]                                       every finding: file, line, kind, text
    scripts/check_texts.py --self-test

Kinds:

  name     a name in backticks whose last part no code of the library, of Mathlib or of Lean has
  path     a file or a module of the library, or of AxiomMath, that is not there
  tag      a Stacks tag that no declaration of the library or of Mathlib carries, that the file does not list under "References",
           and that is not the origin of a declaration in its docstring, `([Stacks, Tag 01XR])`
  heading  a heading that is only a number of a source (`### Stacks 034Z`)
  only     a docstring or a comment that is only a citation

The baseline `scripts/texts-baseline.tsv` has a number for each kind and file; it only shrinks.  The notices of the
files taken from AxiomMath, the paragraphs `Source statement: …` and the lists of references are not read for `path` and `only`.
"""
import argparse, collections, os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BASE = 'scripts/texts-baseline.tsv'
PARTS = 'Preliminaries|SchemeTheory|AlgebraicSpaceTheory|TriangulatedCategories|DerivedCategoriesInGeometry|TopicsForDerivedCategoriesInGeometry'
TEXT = re.compile(r'"(?:[^"\\]|\\.)*"|(/-(?:[^/-]|-(?!/)|/(?!-)|/-(?:[^/-]|-(?!/)|/(?!-))*-/)*-/)|(--[^\n]*)', re.S)
WORD = re.compile(r"[\w'₀-₉!]+")
MADE = re.compile(r"(?:_apply|_app|_hom|_inv|_assoc|_def|_iff|'|_coe|_symm|_obj|_map|_eq|_toFun|_val|_left|_right|_fst|_snd)+$")
TAG = r'(?=[0-9A-Z]*[0-9])[0-9A-Z]{4}\b'
CITED = re.compile(rf'(?:Stacks(?: Project)?\]?,?(?: \(?[Tt]ags?)?|\b[Tt]ags?) \[?({TAG}(?:(?:,| and|, and|/| or|–) (?:[Tt]ag )?{TAG})*)')
NUMBER = r'(?:Lemmas?|Propositions?|Theorems?|Corollar(?:y|ies)|Definitions?|Remarks?|Examples?|Sections?|Situations?|Setups?)'
CITATION = re.compile(rf'\[[^\[\]]*\]\(https?://[^)]*\)|\[[A-Z][\w+]*(?:[,;:][^\[\]]*)?\]|(?:the )?Stacks(?: Project)?,?(?: [Tt]ags?)?(?: {TAG}(?:,| and)?)+|\b[Tt]ags?(?: {TAG}(?:,| and)?)+'
                      rf'|\b(?:[A-Z]\w*\d\d\w?,? )?{NUMBER} [\dA-Z]+(?:\.\d+)+\w*')
STOP = set('the of and in to by is are an as see also this that it for from cf part first second third half case implies condition'.split())


def lean_files(top):
    for d, _, names in os.walk(top):
        for n in names:
            if n.endswith('.lean'): yield os.path.join(d, n)


def read(p):
    with open(p, encoding='utf8') as h: return h.read()


def texts_of(t):
    """The texts of a file: (offset, text, is it a module docstring)."""
    for m in TEXT.finditer(t):
        if m.group(1) or m.group(2): yield m.start(), m.group(), m.group().startswith('/-!')


def code_of(t):
    return TEXT.sub(lambda m: m.group() if not (m.group(1) or m.group(2)) else ' ', t)


def tags_in(code):
    return {x for m in re.finditer(r'@\[(?:[^\[\]"]|"(?:[^"\\]|\\.)*"|\[[^\[\]]*\])*\]|\badd_to_stacks \w+', code, re.S)
            for x in re.findall(r'stacks (' + TAG + ')', m.group())}


def findings(rel, t, there, files, tags):
    """The findings of one file: (line, kind, text)."""
    found = []
    listed = {x for _, s, module in texts_of(t) if module for x in re.findall(TAG, s.partition('## References')[2])}
    for at, s, module in texts_of(t):
        if 'Copyright' in s or re.match(r'/-\s*(?:From|Added to) AxiomMath', s): continue
        add = lambda i, kind, x: found.append((t.count('\n', 0, at + i) + 1, kind, x))
        body = re.sub(r'Source statement.*?(?=\n\s*\n|-/|$)', lambda m: re.sub(r'[^\n]', ' ', m.group()), s, flags=re.S)
        for m in re.finditer(r"`([A-Za-z_][\w.'₀-₉!]*)`", body):
            n = m.group(1); last = n.split('.')[-1]
            if len(last) > 8 and re.search(r'[a-z][A-Z]|_[a-z]|\.', n) and not n.endswith('.lean') and n not in files \
                    and n.split('.')[0] not in ('StacksFrontier', 'StacksCore') and last not in there and MADE.sub('', last) not in there: add(m.start(), 'name', n)
        for m in re.finditer(rf'(?:library/)?\b((?:{PARTS}|StacksFrontier|StacksCore|StacksAxioms)(?:/\w+)*/\w+\.lean)\b|(?<![\w./])((?:{PARTS}|StacksFrontier|StacksCore)(?:\.[A-Z]\w*)+)(?![\w/])|\bmain\.tex\b', body):
            x = m.group(1) or m.group(2) or m.group()
            if (x[:-5].replace('/', '.') if x.endswith('.lean') else x) not in files: add(m.start(), 'path', x)
        prose = body.partition('## References')[0] if module else body
        for m in CITED.finditer(prose):
            for x in re.findall(TAG, m.group(1)):
                if x not in tags and x not in listed and not (s.startswith('/--') and re.search(r'(?:\(\[?|\*\*\[?)$', prose[:m.start()])): add(m.start(), 'tag', x)
        for m in re.finditer(r'^[ \t]*(?:/-!)?[ \t]*#+ (.+?)(?:-/)?$', prose, re.M) if s.startswith('/-') and not s.startswith('/--') else ():
            if CITATION.search(m.group(1)) and len(rest(m.group(1))) < 2: add(m.start(), 'heading', m.group(1).strip())
        if not module and CITATION.search(prose) and len(rest(prose)) < 2 and not re.search(r'[`$]', CITATION.sub(' ', prose)): add(0, 'only', ' '.join(prose.split())[:100])
    return found


def rest(s):
    return [w for w in re.findall(r'[^\W\d_]{2,}', CITATION.sub(' ', s)) if w.lower() not in STOP]


def known(root, packages, lean):
    there, files, tags = set(), set(), set()
    for top in (f'{root}/library', packages, lean):
        if not os.path.isdir(top): sys.exit(f'check_texts: no folder {top}')
        for p in lean_files(top):
            c = code_of(read(p)); there.update(WORD.findall(c)); there.add(os.path.basename(p)[:-5]); tags |= tags_in(c) if 'stacks' in c else set()
            if top.endswith('/library'):
                rel = os.path.relpath(p, top)[:-5].split('/'); there.update(rel)
                files.update('.'.join(rel[:i]) for i in range(1, len(rel) + 1))
    return there, files, tags


def self_test():
    t = '''/-!
# A title with words

## Stacks 034Z

By [Stacks, Tag 01AB] and [Stacks, Tag 01AC]; see `Preliminaries.Gone` and `library/Preliminaries/There.lean`.

## References

* [Stacks, Tag 01AC]
-/
/-- The map `goneDeclaration` and `presentDeclaration_assoc`, of [Stacks, Tag 01AA]. -/
def presentDeclaration := "goneInAString `goneDeclaration2`"
-- Stacks 01AA
'''
    got = [(l, k) for l, k, _ in findings('f', t, {'presentDeclaration'}, {'Preliminaries', 'Preliminaries.There'}, {'01AA'})]
    assert sorted(got) == [(4, 'heading'), (4, 'tag'), (6, 'path'), (6, 'tag'), (12, 'name'), (14, 'only')], got
    print('self-test passed')


def main():
    a = argparse.ArgumentParser(); a.add_argument('files', nargs='*'); a.add_argument('--packages', default='.lake/packages'); a.add_argument('--lean')
    a.add_argument('--update', action='store_true'); a.add_argument('--list', action='store_true'); a = a.parse_args()
    os.chdir(ROOT)
    os.environ['PATH'] += os.pathsep + os.path.expanduser('~/.elan/bin')
    lean = a.lean or subprocess.run(['lean', '--print-prefix'], capture_output=True, text=True, check=True).stdout.strip() + '/src'
    there, files, tags = known('.', a.packages, lean)
    old = {}
    if os.path.exists(BASE):
        for l in open(BASE, encoding='utf8'):
            if l.strip() and l[0] != '#': k, p, n = l.rstrip('\n').split('\t'); old[k, p] = int(n)
    count, bad = collections.Counter(), 0
    for p in sorted(a.files or lean_files('library')):
        if p.startswith('library/lean/'): continue
        got = findings(p, read(p), there, files, tags); n = collections.Counter(k for _, k, _ in got)
        for k in n: count[k, p] = n[k]
        for l, k, x in got:
            new = n[k] > old.get((k, p), 0)
            if a.list or new and not a.update: print(f'{p}:{l}\t{k}\t{x}')
            bad += new
    if a.update:
        up = [x for x in count if count[x] > old.get(x, 0)] if old else []
        if up: sys.exit(f'check_texts: {len(up)} counts would grow, for example {up[0]}')
        keep = {x: n for x, n in old.items() if a.files and x[1] not in a.files}
        with open(BASE, 'w', encoding='utf8') as h:
            h.write('# kind, file, number: the findings of check_texts.py; the numbers only shrink\n' + ''.join(f'{k}\t{p}\t{n}\n' for (k, p), n in sorted({**keep, **count}.items())))
        bad = 0
    print('check_texts:', ', '.join(f'{n} {k}' for k, n in sorted(collections.Counter({k: sum(v for (q, _), v in count.items() if q == k) for k in {q for q, _ in count}}).items())) or 'nothing found')
    return bool(bad)


if __name__ == '__main__':
    sys.exit(self_test() if sys.argv[1:] == ['--self-test'] else main())
