#!/usr/bin/env python3
"""The texts of `library/` point to what exists: docstrings, module docstrings and comments.

    scripts/check_texts.py [--packages DIR] [--lean DIR] [--update] [FILE …]     exit 1 on a finding above the baseline
    scripts/check_texts.py --list [FILE …]                                       every finding: file, line, kind, text
    scripts/check_texts.py --self-test

Kinds:

  name     a name in backticks whose last part no code of the library, of Mathlib or of Lean has
  path     a file or a module of the library, or of AxiomMath, that is not there
  tag      a Stacks tag that no declaration of the library or of Mathlib carries, that the file does not list under
           "References", and that is not the origin of a declaration in its docstring, `([Stacks, Tag 01XR])`
  heading  a heading that is only a number of a source (`### Stacks 034Z`)
  only     a docstring or a comment that is only a citation
  entry    a line of a list in an introduction, a declaration and a number of a source without a word on what is proved

The baseline `scripts/texts-baseline.tsv` has a number for each kind and file; it only shrinks.  `--update` writes it and
refuses a number above the old one.  The notices of the files taken from AxiomMath, the paragraphs `Source statement: …`
and the lists of references are not read for `path` and `only`.
"""
import argparse
import collections
import contextlib
import io
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BASE = 'scripts/texts-baseline.tsv'
HEAD = '# kind, file, number: the findings of check_texts.py; the numbers only shrink\n'
PARTS = ('Preliminaries|SchemeTheory|AlgebraicSpaceTheory|TriangulatedCategories|DerivedCategoriesInGeometry|'
         'TopicsForDerivedCategoriesInGeometry')
OTHERS = 'StacksFrontier|StacksCore'
# A character `'"'` or a string, which are code; a comment, which may contain others; a comment to the end of the line.
TEXT = re.compile(r"""'\\?"'|"(?:[^"\\]|\\.)*"|"""
                  r'(/-(?:[^/-]|-(?!/)|/(?!-)|/-(?:[^/-]|-(?!/)|/(?!-))*-/)*-/)|(--[^\n]*)', re.S)
WORD = re.compile(r"[\w'₀-₉!]+")
# What Mathlib's attributes and Lean add to a name.
MADE = re.compile(r"(?:_apply|_app|_hom|_inv|_assoc|_def|_iff|'|_coe|_symm|_obj|_map|_eq|_toFun|_val|_left|_right|"
                  r"_fst|_snd)+$")
NAME = re.compile(r"`([A-Za-z_][\w.'₀-₉!]*)`")
PATH = re.compile(rf'(?:library/)?\b((?:{PARTS}|{OTHERS}|StacksAxioms)(?:/\w+)*/\w+\.lean)\b|'
                  rf'(?<![\w./])((?:{PARTS}|{OTHERS})(?:\.[A-Z]\w*)+)(?![\w/])|\bmain\.tex\b')
TAG = r'(?=[0-9A-Z]*[0-9])[0-9A-Z]{4}\b'
CITED = re.compile(rf'(?:Stacks(?: Project)?\]?,?(?: \(?[Tt]ags?)?|\b[Tt]ags?) '
                   rf'\[?({TAG}(?:(?:,| and|, and|/| or|–) (?:[Tt]ag )?{TAG})*)')
# What stands before a tag that a docstring names as the origin of its declaration.
ORIGIN = re.compile(r'(?:\(\[?|\*\*\[?)$')
ATTRIBUTE = re.compile(r'@\[(?:[^\[\]"]|"(?:[^"\\]|\\.)*"|\[[^\[\]]*\])*\]|\badd_to_stacks \w+', re.S)
NUMBER = (r'(?:Lemmas?|Propositions?|Theorems?|Corollar(?:y|ies)|Definitions?|Remarks?|Examples?|Sections?|Situations?|'
          r'Setups?)')
CITATION = re.compile(rf'\[[^\[\]]*\]\(https?://[^)]*\)|\[[A-Z][\w+]*(?:[,;:][^\[\]]*)?\]|'
                      rf'(?:the )?Stacks(?: Project)?,?(?: [Tt]ags?)?(?: {TAG}(?:,| and)?)+|'
                      rf'\b[Tt]ags?(?: {TAG}(?:,| and)?)+|'
                      rf'\b(?:[A-Z]\w*\d\d\w?,? )?{NUMBER} [\dA-Z]+(?:\.\d+)+\w*')
HEADING = re.compile(r'^[ \t]*(?:/-!)?[ \t]*#+ (.+?)(?:-/)?$', re.M)
ENTRY = re.compile(r'(?m)^[ \t]*[*-] ((?:.|\n(?!\s*[*-] |\s*\n|\s*#))*)')
NAMES = re.compile(r'(?:\*\*)?`[^`\s]*`(?:(?:,| and|, and| /) `[^`\s]*`)*(?:\*\*)?[ :—,.(–-]*')
LABEL = re.compile(r'\(`[a-z]+:[^`]*`\)|\*\*|\bas printed\b')
STOP = set('the of and in to by is are an as see also this that it for from cf part first second third half case implies '
           'condition'.split())


def lean_files(top):
    """The Lean files below a folder."""
    for folder, _, names in os.walk(top):
        for name in names:
            if name.endswith('.lean'):
                yield os.path.join(folder, name)


def read(path):
    """The text of a file."""
    with open(path, encoding='utf8') as h:
        return h.read()


def is_text(m):
    """Whether a match of `TEXT` is a comment and not a string."""
    return bool(m[1] or m[2])


def code_of(t):
    """A file without its comments."""
    return TEXT.sub(lambda m: ' ' if is_text(m) else m[0], t)


def tags_in(code):
    """The Stacks tags in the attributes of a file."""
    return {x for m in ATTRIBUTE.finditer(code) for x in re.findall(f'stacks ({TAG})', m[0])}


def rest(s):
    """The words of a text that are no citation and say something."""
    return [w for w in re.findall(r'[^\W\d_]{2,}', CITATION.sub(' ', s)) if w.lower() not in STOP]


def only_cites(s):
    """Whether a text has a citation and besides it no formula."""
    return bool(CITATION.search(s)) and not re.search(r'[`$]', CITATION.sub(' ', s))


def names(body, there, files):
    """The names in backticks that are not there, as (offset, name)."""
    for m in NAME.finditer(body):
        name, last = m[1], m[1].split('.')[-1]
        if len(last) <= 8 or not re.search(r'[a-z][A-Z]|_[a-z]|\.', name):
            continue
        if name.endswith('.lean') or name in files or name.split('.')[0] in OTHERS.split('|'):
            continue
        if last not in there and MADE.sub('', last) not in there:
            yield m.start(), name


def paths(body, files):
    """The files and modules that are not there, as (offset, path)."""
    for m in PATH.finditer(body):
        path = m[1] or m[2] or m[0]
        if (path[:-5].replace('/', '.') if path.endswith('.lean') else path) not in files:
            yield m.start(), path


def lost_tags(prose, tags, docstring):
    """The cited tags that are not in `tags`, as (offset, tag); a docstring may name the origin of its declaration."""
    for m in CITED.finditer(prose):
        if not (docstring and ORIGIN.search(prose[:m.start()])):
            for tag in re.findall(TAG, m[1]):
                if tag not in tags:
                    yield m.start(), tag


def entries(prose):
    """The lines of a list with a declaration and a citation without a word on what is proved, as (offset, line)."""
    for m in ENTRY.finditer(prose):
        line = ' '.join(m[1].split())
        said = LABEL.sub(' ', NAMES.sub('', line, count=1))
        if NAMES.match(line) and only_cites(said) and not rest(said):
            yield m.start(), line[:100]


def findings(t, there, files, tags):
    """The findings of a file: (line, kind, text)."""
    texts = [(m.start(), m[0]) for m in TEXT.finditer(t) if is_text(m)]
    listed = {x for _, s in texts if s.startswith('/-!') for x in re.findall(TAG, s.partition('## References')[2])}
    found = []
    for at, s in texts:
        if 'Copyright' in s or re.match(r'/-\s*(?:From|Added to) AxiomMath', s):
            continue
        module, docstring = s.startswith('/-!'), s.startswith('/--')
        body = re.sub(r'Source statement.*?(?=\n\s*\n|-/|$)', lambda m: re.sub(r'[^\n]', ' ', m[0]), s, flags=re.S)
        prose = body.partition('## References')[0] if module else body
        kinds = {'name': names(body, there, files), 'path': paths(body, files),
                 'tag': lost_tags(prose, tags | listed, docstring)}
        if s.startswith('/-') and not docstring:
            kinds['heading'] = ((m.start(), m[1].strip()) for m in HEADING.finditer(prose)
                                if CITATION.search(m[1]) and len(rest(m[1])) < 2)
        if module:
            kinds['entry'] = entries(prose)
        elif only_cites(prose) and len(rest(prose)) < 2:
            kinds['only'] = [(0, ' '.join(prose.split())[:100])]
        found += [(t.count('\n', 0, at + i) + 1, kind, x) for kind, places in kinds.items() for i, x in places]
    return found


def known(packages, lean):
    """The words of the code of the library, of Mathlib and of Lean; the library's files and folders; the Stacks tags."""
    there, files, tags = set(), set(), set()
    for top in ('library', packages, lean):
        if not os.path.isdir(top):
            sys.exit(f'check_texts: no folder {top}')
        for path in lean_files(top):
            code = code_of(read(path))
            there.update(WORD.findall(code))
            there.add(os.path.basename(path)[:-5])
            tags |= tags_in(code)
            if top == 'library':
                module = os.path.relpath(path, top)[:-5].split('/')
                there.update(module)
                files.update('.'.join(module[:i]) for i in range(1, len(module) + 1))
    return there, files, tags


def baseline(path):
    """The numbers of the baseline, for each kind and file; `None` if there is no baseline."""
    if not os.path.exists(path):
        return None
    lines = [x.split('\t') for x in read(path).splitlines() if x.strip() and x[0] != '#']
    return {(kind, f): int(n) for kind, f, n in lines}


def update(count, path, files):
    """Write the baseline; it refuses a number above the old one.  With `files` the others keep theirs."""
    old = baseline(path)
    grown = [] if old is None else [x for x in sorted(count) if count[x] > old.get(x, 0)]
    if grown:
        print(f'check_texts: {len(grown)} counts would grow, for example {grown[0]}')
        return 1
    kept = {x: n for x, n in (old or {}).items() if files and x[1] not in files}
    with open(path, 'w', encoding='utf8') as h:
        h.write(HEAD)
        h.writelines(f'{kind}\t{f}\t{n}\n' for (kind, f), n in sorted({**kept, **count}.items()))
    return 0


def self_test():
    t = """/-!
# A title with words

## Stacks 034Z

By [Stacks, Tag 01AB] and [Stacks, Tag 01AC]; see `Preliminaries.Gone` and `library/Preliminaries/There.lean`.

* `presentDeclaration`: [Stacks, Tag 01AA (2)].
* `presentDeclaration`: the map ([Stacks, Tag 01AA]).

## References

* [Stacks, Tag 01AC]
-/
/-- The map `goneDeclaration` and `presentDeclaration_assoc`, of [Stacks, Tag 01AA]. -/
def presentDeclaration := "goneInAString `goneDeclaration2`"
def quote := '"'
-- Stacks 01AA
def another := '\\"'
"""
    got = [(line, kind) for line, kind, _ in
           findings(t, {'presentDeclaration'}, {'Preliminaries', 'Preliminaries.There'}, {'01AA'})]
    assert sorted(got) == [(4, 'heading'), (4, 'tag'), (6, 'path'), (6, 'tag'), (8, 'entry'), (15, 'name'),
                           (18, 'only')], got
    one, two = {('name', 'a.lean'): 1}, {('name', 'a.lean'): 1, ('tag', 'b.lean'): 2}
    with tempfile.TemporaryDirectory() as folder, contextlib.redirect_stdout(io.StringIO()):
        path = os.path.join(folder, 'baseline.tsv')
        for count, files, status, after in (
                (two, [], 0, two), (one, ['a.lean'], 0, two), ({}, ['b.lean'], 0, one), (two, [], 1, one),
                ({}, [], 0, {}), (one, [], 1, {})):
            assert update(count, path, files) == status and baseline(path) == after, (count, files)
    print('check_texts self-test: ok')


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('files', nargs='*')
    parser.add_argument('--packages', default='.lake/packages')
    parser.add_argument('--lean')
    parser.add_argument('--update', action='store_true')
    parser.add_argument('--list', action='store_true')
    parser.add_argument('--self-test', action='store_true')
    args = parser.parse_args()
    if args.self_test:
        return self_test()
    os.chdir(ROOT)
    os.environ['PATH'] += os.pathsep + os.path.expanduser('~/.elan/bin')
    lean = args.lean or os.path.join(
        subprocess.run(['lean', '--print-prefix'], capture_output=True, text=True, check=True).stdout.strip(), 'src')
    there, files, tags = known(args.packages, lean)
    old, count, bad = baseline(BASE) or {}, collections.Counter(), 0
    for path in sorted(args.files or lean_files('library')):
        if path.startswith('library/lean/'):
            continue
        found = findings(read(path), there, files, tags)
        here = collections.Counter(kind for _, kind, _ in found)
        count.update({(kind, path): n for kind, n in here.items()})
        for line, kind, x in found:
            new = here[kind] > old.get((kind, path), 0)
            bad += new
            if args.list or new:
                print(f'{path}:{line}\t{kind}\t{x}')
    kinds = collections.Counter()
    for (kind, _), n in count.items():
        kinds[kind] += n
    print('check_texts:', ', '.join(f'{n} {kind}' for kind, n in sorted(kinds.items())) or 'nothing found')
    return update(count, BASE, args.files) if args.update else int(bad > 0)


if __name__ == '__main__':
    sys.exit(main())
