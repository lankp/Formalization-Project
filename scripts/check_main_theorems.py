#!/usr/bin/env python3
"""The pages `results/main-theorems/<KEY>.md` against the statements and the manuscripts.

    python3 scripts/check_main_theorems.py [--self-test]

A page gives, for the results of the introduction of the source `KEY`, the printed statement (a
quotation, `> …`), the Lean statement (a block `lean`) and the meaning of its words.  Reported:
* a theorem, proposition or corollary of the introduction, the first section of
  `manuscripts/<KEY>/main.tex`, without a section `## Theorem 1.2 …` on the page, and a section of
  such a name that is not a numbered result of the manuscript;
* a section without a quotation, or whose quotation differs from the printed statement: the texts
  are compared by `scripts/check_quotes.py`, which says what it lets pass, and here the statement
  is quoted whole.  A result that the quotation names (`Theorem 1.5`) is one that the print cites
  there;
* a Lean theorem on the page that differs, spaces apart, from the theorem of that name in the files
  `Preprints/….lean` that the page names, and a `variable` that these files do not declare;
* a theorem of these files named after a result with a section that is missing there;
* a Lean theorem in `README.md`, the page on what the others share, that is in no file of
  `Preprints/`;
* no page, a source with a file in `Preprints/` and without a page, a page for no manuscript, and a
  page without a section or a Lean theorem.
Exit 1 if anything is reported.  The self-test plants a defect of each kind.
"""
import os
import re
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_preprints import lean_files, lean_name  # noqa: E402
from check_quotes import differences, tokens  # noqa: E402
from source_table import strip_comment, tex_results  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PAGES = 'results/main-theorems'
KINDS = ('Theorem', 'Proposition', 'Corollary')
SECTION = re.compile(r'^## ((?:' + '|'.join(KINDS) + r') [\w.]+)(?![\w.])')
BINDER = {'(': ')', '{': '}', '[': ']', '⦃': '⦄'}


def read(root, path):
    with open(os.path.join(root, path), encoding='utf8') as handle:
        return handle.read()


def squeeze(text):
    return ' '.join(text.split())


def without_comments(text):
    return re.sub(r'/-.*?-/', '', text, flags=re.S)


def lean_theorems(text):
    """The statements of the theorems of a Lean text without comments: name -> statement, spaces
    collapsed, without what follows the final `:=`."""
    out = {}
    for part in re.split(r'^(?=theorem )', text, flags=re.M)[1:]:
        statement = re.split(r'\n\s*\n|\n  sorry\b', part)[0]
        out[part.split()[1]] = re.sub(r'\s*:=( by)?$', '', squeeze(statement))
    return out


def variables(text):
    """The binders of the `variable` commands of a Lean text, spaces collapsed."""
    out = []
    for command in re.findall(r'^variable\b((?:.|\n(?![^\s]|\s*\n))*)', text, re.M):
        depth, start = [], None
        for i, char in enumerate(command):
            if char in BINDER:
                start = i if not depth else start
                depth.append(BINDER[char])
            elif depth and char == depth[-1]:
                depth.pop()
                if not depth:
                    out.append(squeeze(command[start:i + 1]))
    return out


def introduction(root, key):
    """The numbered results of the manuscript with their TeX, and those of its first section."""
    text = read(root, f'manuscripts/{key}/main.tex')
    source = '\n'.join(strip_comment(line) for line in text.split('\n'))
    results = {r.name(): (r, source[r.start:r.stop]) for r in tex_results(text)}
    second = [m.start() for m in re.finditer(r'\\section\*?\{', source)][1:2]
    end = second[0] if second else len(source)
    return results, [name for name, (r, _) in results.items() if r.title in KINDS and r.start < end]


def sections(page):
    """The parts of a page: (name of the result or None, text)."""
    out = [(None, '')]
    for line in page.split('\n'):
        if line.startswith('## '):
            m = SECTION.match(line)
            out.append((m.group(1) if m else None, ''))
        out[-1] = out[-1][0], out[-1][1] + line + '\n'
    return out


def blocks(text):
    return re.findall(r'^```lean\n(.*?)^```', text, re.M | re.S)


def misquoted(quotation, tex, results):
    """How a quotation differs from the printed statement `tex`."""
    if not quotation.strip():
        return ['no printed statement']
    out = []
    for kind, mine, theirs, before in differences(tokens(quotation, True), tokens(tex, False)):
        out.append(f'{kind} after "{" ".join(before)}": "{" ".join(mine)}" for '
                   f'"{" ".join(theirs)}"')
    cited = {label.strip() for group in re.findall(r'\\[cC]?ref\{([^}]*)\}', tex)
             for label in group.split(',')}
    names = {name for name, (r, _) in results.items()
             if r.label in cited or cited & set(r.items)}
    for name in re.findall(r'\b(?:' + '|'.join(sorted({r.title for r, _ in results.values()}))
                           + r') (?:[A-Z]|\d+)\.\d+', quotation):
        if name not in names:
            out.append(f'the print does not cite {name}')
    return out


def check_page(root, key):
    path = f'{PAGES}/{key}.md'
    if not os.path.exists(os.path.join(root, f'manuscripts/{key}/main.tex')):
        return [f'{path}: no manuscript manuscripts/{key}/main.tex']
    page, problems = read(root, path), []
    named = sorted(set(re.findall(rf'Preprints/(?:Spaces/|Full/)?{key}\.lean', page)))
    absent = [name for name in named if not os.path.exists(os.path.join(root, name))]
    if absent or not named:
        return [f'{path}: names no file Preprints/….lean that exists']
    lean = '\n\n'.join(without_comments(read(root, name)) for name in named)
    stated, declared = lean_theorems(lean), variables(lean)
    results, intro = introduction(root, key)
    labels = {lean_name(label): name for name, (r, _) in results.items()
              for label in [r.label, *r.items] if label}
    of_result = {}  # the theorem -> the result with the longest label that begins its name
    for theorem in stated:
        found = [label for label in labels if re.fullmatch(re.escape(label) + r'(\d.*|_.*)?', theorem)]
        if found:
            of_result[theorem] = labels[max(found, key=len)]
    parts, seen, shown = sections(page), set(), 0
    for name, text in parts:
        for block in blocks(text):
            for binder in variables(block):
                if binder not in declared:
                    problems.append(f'{path}: not a variable of {' and '.join(named)}: {binder}')
            for theorem, statement in lean_theorems(block).items():
                shown += 1
                if theorem not in stated:
                    problems.append(f'{path}: no theorem {theorem} in {' and '.join(named)}')
                elif statement != stated[theorem]:
                    problems.append(f'{path}: {theorem} is not the statement in {' and '.join(named)}')
        if name is None:
            continue
        seen.add(name)
        if name not in results:
            problems.append(f'{path}: {name} is not a numbered result of the manuscript')
            continue
        tex = results[name][1]
        quotation = '\n'.join(re.findall(r'^> ?(.*)', text, re.M))
        problems += [f'{path}: {name}: {x}' for x in misquoted(quotation, tex, results)]
        here = {t for block in blocks(text) for t in lean_theorems(block)}
        for theorem, owner in of_result.items():
            if owner == name and theorem not in here:
                problems.append(f'{path}: {name}: the theorem {theorem} is missing')
        if not here:
            problems.append(f'{path}: {name}: no Lean statement')
    problems += [f'{path}: no section for {name}' for name in intro if name not in seen]
    if not seen or not shown:
        problems.append(f'{path}: {len(seen)} sections and {shown} Lean theorems read')
    return problems


def check_readme(root):
    """The Lean theorems that `README.md` shows as examples."""
    path = f'{PAGES}/README.md'
    if not os.path.exists(os.path.join(root, path)):
        return []
    stated = {}
    for name in lean_files(root, 'Preprints'):
        for theorem, text in lean_theorems(without_comments(read(root, name))).items():
            stated.setdefault(theorem, set()).add(text)
    return [f'{path}: {theorem} is not the statement of a theorem of Preprints/'
            for block in blocks(read(root, path)) for theorem, text in lean_theorems(block).items()
            if text not in stated.get(theorem, ())]


def check(root):
    folder = os.path.join(root, PAGES)
    pages = sorted(f[:-3] for f in os.listdir(folder)
                   if f.endswith('.md') and f != 'README.md') if os.path.isdir(folder) else []
    if not pages:
        return [], [f'no page in {PAGES}/']
    problems = [problem for key in pages for problem in check_page(root, key)]
    keys = {os.path.basename(path)[:-5] for path in lean_files(root, 'Preprints')}
    problems += [f'{PAGES}/{key}.md: missing' for key in sorted(keys - set(pages))]
    return pages, problems + check_readme(root)


TEX = r"""\newtheorem{theorem}{Theorem}[section]
\newtheorem{corollary}[theorem]{Corollary}
\begin{document}
\section{Introduction}
\begin{theorem}
  \label{thm:one}
  Let $X$ be a scheme. % a comment
  The following are equivalent:
  \begin{enumerate}
    \item $X$ is regular
    \item $\operatorname{Perf}(X)=D^b_{\operatorname{coh}}(X)$.
  \end{enumerate}
\end{theorem}
\begin{corollary}
  \label{cor:two}
  The conclusion of \Cref{thm:one} holds for affine schemes.
\end{corollary}
\section{Proofs}
\begin{theorem}
  \label{thm:later}
  Nothing.
\end{theorem}
\end{document}
"""
LEAN = """namespace K
variable {X : Scheme} (f : X ⟶ X)
  [IsProper f]

/-- One. -/
theorem thm_one (h : P X) :
    A X ↔ B X := by
  sorry

/-- Two. -/
theorem cor_two_affine : C X := by
  sorry

/-- Two. -/
theorem cor_two_general : D X := by
  sorry
end K
"""
PAGE = """# K

The statements of `Preprints/K.lean`.

```lean
variable {X : Scheme} (f : X ⟶ X) [IsProper f]
```

## Theorem 1.1

> Let $X$ be a scheme.  The following are
> equivalent: (1) $X$ is regular (2) $\\mathrm{Perf}(X) = D^b_{\\mathrm{coh}}(X)$.

```lean
theorem thm_one (h : P X) : A X ↔ B X
```

## Corollary 1.2

> The conclusion of Theorem 1.1 holds for affine schemes.

```lean
theorem cor_two_affine : C X :=
```

```lean
theorem cor_two_general : D X :=
```
"""
README = """```lean
theorem thm_one (h : P X) :
    A X ↔ B X
```
"""


def self_test():
    """The correct pages pass; each planted defect is reported, with the expected words."""
    page, readme, lean = f'{PAGES}/K.md', f'{PAGES}/README.md', 'Preprints/K.lean'
    good = {page: PAGE, readme: README, lean: LEAN, 'manuscripts/K/main.tex': TEX}
    corollary = PAGE[PAGE.index('## Corollary'):]
    quote = PAGE[PAGE.index('> Let'):PAGE.index('```lean\ntheorem thm_one')]
    planted = [
        ('no page in', {page: None, readme: None}),
        ('L.md: missing', {'Preprints/L.lean': LEAN}),
        ('no manuscript', {f'{PAGES}/M.md': PAGE}),
        ('names no file', {page: PAGE.replace('Preprints/K.lean', 'the library')}),
        ('names no file', {lean: None, 'Preprints/Full/K.lean': LEAN}),
        ('not a variable', {page: PAGE.replace('(f : X ⟶ X)', '(f : X ⟶ Y)')}),
        ('thm_one is not the statement in', {page: PAGE.replace('A X ↔ B X', 'A X → B X')}),
        ('thm_one is not the statement in', {lean: LEAN.replace('(h : P X)', '(h : Q X)')}),
        ('no theorem thm_three', {page: PAGE.replace('theorem thm_one', 'theorem thm_three')}),
        ('theorem cor_two_general is missing',
         {page: PAGE.replace('theorem cor_two_general : D X :=', '')}),
        ('Corollary 1.2: no Lean statement', {page: PAGE.replace('theorem cor_two', 'lemma x')}),
        ('Theorem 1.7 is not a numbered result',
         {page: PAGE.replace('## Theorem 1.1', '## Theorem 1.7')}),
        ('no section for Theorem 1.1', {page: PAGE.replace('## Theorem 1.1', '## Theorem 1.7')}),
        ('no section for Corollary 1.2', {page: PAGE.replace(corollary, '')}),
        ('no printed statement', {page: PAGE.replace(quote, '')}),
        ('CHANGED', {page: PAGE.replace('is regular', 'is smooth')}),
        ('CHANGED', {'manuscripts/K/main.tex': TEX.replace('a scheme.', 'a stack.')}),
        ('OMITTED', {page: PAGE.replace('following are', 'are')}),
        ('PARTIAL', {page: PAGE.replace('Let $X$ be a scheme.  ', '')}),
        ('BRACKET', {page: PAGE.replace('Let $X$ be a scheme.', '[...]')}),
        ('does not cite Theorem 2.1', {page: PAGE.replace('of Theorem 1.1', 'of Theorem 2.1')}),
        ('0 sections and 0 Lean theorems', {page: 'The statements of `Preprints/K.lean`.\n'}),
        ('README.md: thm_one is not', {readme: README.replace('↔', '→')}),
    ]
    bad = 0
    for words, change in [(None, {}), (None, {readme: None})] + planted:
        with tempfile.TemporaryDirectory() as root:
            for path, text in {**good, **change}.items():
                if text is not None:
                    os.makedirs(os.path.dirname(os.path.join(root, path)), exist_ok=True)
                    with open(os.path.join(root, path), 'w', encoding='utf8') as handle:
                        handle.write(text)
            problems = check(root)[1]
        if problems if words is None else not any(words in p for p in problems):
            bad += 1
            print(f'self-test: expected {words or "no problem"}, got {problems}')
    print(f'check_main_theorems self-test: {"FAIL" if bad else "OK"} '
          f'({len(planted)} planted defects)')
    return 1 if bad else 0


def main(argv):
    if argv not in ([], ['--self-test']):
        print(__doc__)
        return 2
    if argv:
        return self_test()
    pages, problems = check(ROOT)
    for problem in problems:
        print(problem)
    print(f'check_main_theorems: {len(problems)} problem(s) on {len(pages)} page(s)')
    return 1 if problems else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
