#!/usr/bin/env python3
"""The gates whose findings in older code are baselines that only shrink (AGENTS.md, "Checks").

    python3 scripts/check_gates.py [--log BUILD_LOG]... [--update]

Counts findings per file and kind, compares them with `scripts/gates-baseline.txt` and fails on
any count above its baseline (a new finding); a count below its baseline is reported, and the
orchestrator then shrinks the baseline with `--update` (AGENTS.md, hard rule 4).  The kinds:

* `header`: the file does not begin with the header of AGENTS.md, "Files and Documentation";
* `module-docstring`: no module docstring (`/-! … -/`) right after the imports;
* `file-length`: more than 1 500 lines (not for `Preprints/`: the comparator takes one
  challenge module for a source and a tier);
* `backward-option`, `allowUnsafeReducibility`, `maxHeartbeats`: occurrences of
  `set_option backward.…`, of `allowUnsafeReducibility` and of `set_option maxHeartbeats`;
* `warning:<kind>`: build warnings, read from the Lake logs given with `--log` (Lake replays the
  warnings of modules already built; a warning in several logs counts once); `<kind>` is the
  linter's name, or a short name of the message.  Without `--log` these are not compared.  A file that no log mentions keeps its
  baseline, since its library was not built, unless the file is gone;
* `root-import`: a module of `FourierMukai/` that no root file imports, or that several do;
* `layer`: an import against "Architecture" in AGENTS.md (a library module importing a root file or
  a test module; a module importing one of a higher tier; a module of the first tier importing
  AxiomMath; a module of the second tier importing an AxiomMath module that
  `scripts/axiommath/spaces-imports.txt` does not list), or a top-level entry of the repository
  that the table `TOP` below does not know.

Lean files are the tracked `*.lean` outside `StacksProject/` (AxiomMath's, AGENTS.md, hard rule 8).
Exit 1 if there is a new finding.
"""
import argparse, collections, os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BASELINE = os.path.join(ROOT, 'scripts', 'gates-baseline.txt')
HEADER = re.compile(r'/-\nCopyright \(c\) \d{4} Pat Lank\. All rights reserved\.\n'
                    r'Released under Apache 2\.0 license as described in the file LICENSE\.\n'
                    r'Authors: Pat Lank\n-/\n')
# The top-level entries of the repository ("Architecture" in AGENTS.md); anything else is a finding.
TOP = {'.claude', '.github', '.gitignore', 'AGENTS.md', 'CLAUDE.md', 'FORMALIZATION.md', 'LICENSE',
       'README.md', 'FourierMukai', 'FourierMukai.lean', 'FourierMukaiSpaces.lean',
       'FourierMukaiFull.lean', 'FourierMukaiTest', 'FourierMukaiExamples', 'Preprints',
       'StacksProject', 'artifacts', 'ci', 'comparator', 'coordination', 'formalization.yaml',
       'lake-manifest.json', 'lakefile.toml', 'lean-toolchain', 'manuscripts', 'results', 'scripts',
       'sources.toml'}
# The root files, by tier: Mathlib alone, AxiomMath's algebraic spaces, the whole library.
ROOTS = ['FourierMukai', 'FourierMukaiSpaces', 'FourierMukaiFull']
MATHLIB = {'Mathlib', 'Batteries', 'Lean', 'Std', 'Init', 'Qq', 'Aesop', 'Plausible',
           'ProofWidgets', 'ImportGraph', 'LeanSearchClient'}
AXIOMMATH = {'Stacks', 'StacksCore', 'StacksFrontier'}
# Build warnings without a linter name, by the words of their message.
MESSAGES = [('designed for use with the module system', 'module-system-import'),
            ('has been deprecated', 'deprecated')]


def git_files():
    out = subprocess.run(['git', '-C', ROOT, 'ls-files'], capture_output=True, text=True,
                         check=True).stdout.split('\n')
    return [f for f in out if f]


IMPORT_BLOCK = re.compile(r'\s*(?:--[^\n]*|/-(?!!).*?-/|module\b|'
                          r'(?:public\s+)?(?:meta\s+)?import\s+([^\s/-]\S*))', re.S)


def import_block(text):
    """The modules a Lean file imports, and the offset where its import block ends: the header,
    comments, `module` and the `import`s (an `import`'s module may be on the next line)."""
    pos, mods = 0, []
    while (m := IMPORT_BLOCK.match(text, pos)) and m.end() > pos:
        if m[1]:
            mods.append(m[1])
        pos = m.end()
    return mods, pos


def imports(text):
    """The modules imported by a Lean file."""
    return import_block(text)[0]


def after_imports(text):
    """The text after the header and the import block."""
    return text[import_block(text)[1]:].lstrip()


def source_findings(files):
    found = collections.Counter()
    lean = [f for f in files if f.endswith('.lean') and not f.startswith('StacksProject/')]
    text = {f: open(os.path.join(ROOT, f), encoding='utf8').read() for f in lean}
    for f, t in text.items():
        if not HEADER.match(t):
            found['header', f] += 1
        if not after_imports(t).startswith('/-!'):
            found['module-docstring', f] += 1
        if t.count('\n') > 1500 and not f.startswith('Preprints/'):
            found['file-length', f] += 1
        for kind, pat in [('backward-option', r'set_option\s+backward\.'),
                          ('allowUnsafeReducibility', r'allowUnsafeReducibility'),
                          ('maxHeartbeats', r'set_option\s+maxHeartbeats')]:
            n = len(re.findall(pat, t))
            if n:
                found[kind, f] += n
    # roots and tiers
    mod = lambda f: f[:-len('.lean')].replace('/', '.')
    library = {mod(f): f for f in lean if f.startswith('FourierMukai/')}
    roots_of = collections.defaultdict(list)
    for t, r in enumerate(ROOTS):
        if r + '.lean' in text:
            for i in imports(text[r + '.lean']):
                if i not in ROOTS:
                    roots_of[i].append(t)
    for m, f in library.items():
        if len(roots_of.get(m, [])) != 1:
            found['root-import', f] += 1
    tier = {m: min(roots_of.get(m, [2])) for m in library}
    listed = {l.strip() for l in open(os.path.join(ROOT, 'scripts/axiommath/spaces-imports.txt'),
                                      encoding='utf8') if l.strip() and not l.startswith('#')}
    for m, f in library.items():
        for i in imports(text[f]):
            head = i.split('.')[0]
            if head in MATHLIB:
                continue
            if head == 'FourierMukai' and i in library:
                ok = tier[i] <= tier[m]
            elif head in AXIOMMATH:
                ok = tier[m] == 2 or (tier[m] == 1 and i in listed)
            else:  # a root file (each module names the modules it uses, so that a new module
                # rebuilds only what depends on it), a test module, the comparator's statements,
                # examples, or unknown
                ok = False
            if not ok:
                found['layer', f] += 1
    for f in lean:
        if f.startswith('FourierMukaiTest/') or mod(f) in ROOTS:
            for i in imports(text[f]):
                if i.split('.')[0] not in MATHLIB | AXIOMMATH and i not in library and i not in ROOTS:
                    found['layer', f] += 1
    for top in sorted({f.split('/')[0] for f in files} - TOP):
        found['layer', top] += 1
    return found


def warning_findings(logs):
    """Build warnings per file and kind, and the files the logs mention."""
    found, seen, counted = collections.Counter(), set(), set()
    for log in logs:
        lines = open(log, encoding='utf8', errors='replace').read().split('\n')
        for n, line in enumerate(lines):
            m = re.match(r'[⚠✔] \[\d+/\d+\] (?:Replayed|Built) (\S+)', line)
            if m:
                seen.add(m[1].replace('.', '/') + '.lean')
            m = re.match(r'warning: (\S+?\.lean)(?::\d+:\d+)?: (.*)', line)
            if not m or line in counted:  # a module built for several targets is in several logs
                continue
            counted.add(line)
            path, msg = m[1], m[2]
            rest = []
            for nxt in lines[n + 1:n + 40]:
                if re.match(r'(warning|error|info): |[⚠✔✖] \[|Build completed', nxt):
                    break
                rest.append(nxt)
            linter = re.search(r'set_option linter\.([A-Za-z.]+) false', '\n'.join(rest))
            if linter:
                kind = 'linter.' + linter[1]
            else:
                kind = next((k for words, k in MESSAGES if words in msg), None)
                kind = kind or re.sub(r'[^a-z0-9]+', '-', re.sub(r'`[^`]*`', '', msg).lower())[:40].strip('-')
            path = os.path.relpath(os.path.join(ROOT, path), ROOT) if not os.path.isabs(path) \
                else os.path.relpath(path, ROOT)
            found['warning:' + kind, path] += 1
            seen.add(path)
    return found, seen


def read_baseline():
    base = collections.Counter()
    if os.path.exists(BASELINE):
        for line in open(BASELINE, encoding='utf8'):
            if line.strip() and not line.startswith('#'):
                kind, path, n = line.rstrip('\n').split('\t')
                base[kind, path] = int(n)
    return base


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--log', action='append', default=[], help='a Lake build log')
    ap.add_argument('--update', action='store_true', help='record the current findings')
    args = ap.parse_args()
    found = source_findings(git_files())
    warnings, seen = warning_findings(args.log)
    found.update(warnings)
    base = read_baseline()
    if args.update:
        # warnings of files that no log mentions are kept, since their library was not built
        keep = {k: n for k, n in base.items() if k[0].startswith('warning:') and k[1] not in seen
                and os.path.exists(os.path.join(ROOT, k[1]))}
        found.update(keep)
        with open(BASELINE, 'w', encoding='utf8') as out:
            out.write('# The findings of scripts/check_gates.py in code written before the gates '
                      '(kind, file, count).\n# Only shrinks (AGENTS.md, hard rule 4); '
                      'regenerate with `scripts/check_gates.py --update --log …`.\n')
            for (kind, path), n in sorted(found.items()):
                out.write(f'{kind}\t{path}\t{n}\n')
        print(f'check_gates: recorded {sum(found.values())} finding(s) in '
              f'{os.path.relpath(BASELINE, ROOT)}')
        return 0
    new, fewer = [], []
    for key in sorted(set(found) | set(base)):
        kind, path = key
        if (kind.startswith('warning:') and path not in seen
                and os.path.exists(os.path.join(ROOT, path))):
            continue
        cur, old = found.get(key, 0), base.get(key, 0)
        if cur > old:
            new.append(f'{path}: {kind}: {cur} (baseline {old})')
        elif cur < old:
            fewer.append(f'{path}: {kind}: {cur} (baseline {old})')
    for line in new:
        print('new finding:', line)
    for line in fewer:
        print('below the baseline (shrink it with --update):', line)
    total = sum(n for (k, p), n in found.items() if not k.startswith('warning:') or p in seen)
    print(f'check_gates: {len(new)} new finding(s), {len(fewer)} count(s) below the baseline, '
          f'{total} finding(s) in all')
    return 1 if new else 0


if __name__ == '__main__':
    sys.exit(main())
