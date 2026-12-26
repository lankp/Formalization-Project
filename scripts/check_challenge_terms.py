#!/usr/bin/env python3
"""The statements of a comparator challenge and of its solution are the same terms.

    python3 scripts/check_challenge_terms.py comparator/Full/GL26b.json [...]
    python3 scripts/check_challenge_terms.py --help

Lake's comparator accepts a solution only if each theorem has the same type, as a term, in the
challenge module and in the solution module, and if every constant on which these types rest is the
same in both: the constants that occur in the types, those that occur in their types, definitions
and proofs, and so on.  The two modules import different files, so either can fail:

* instance search chooses different proofs of the same property in the two modules.  For each
  statement that differs, the script prints the constants that occur in only one of the two types:
  they show which instances to fix by `attribute [local instance 10000]` in both files;
* several modules declare a theorem of the same name and type, usually an instance without a name,
  and Lean keeps the proof of one of them, which depends on the imports.  For each constant that
  differs, the script prints the modules that declare it: importing the same ones in both files
  removes the difference.

The script imports the challenge and the solution of each configuration separately and compares
hashes, before the long export of the comparator.  Both modules must be built.  Equal hashes do not
replace the comparator, which compares the terms themselves and checks the proofs.  Exit 1 if
anything differs or is missing.
"""
import json, os, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ENV = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + os.pathsep + os.environ.get('PATH', ''))
LEAN = '''import Lean
import {module}

open Lean

namespace ChallengeTerms

def hashOf (c : ConstantInfo) : UInt64 :=
  mixHash (mixHash (hash c.levelParams) c.type.hash) <|
    match c with
    | .inductInfo i => mixHash (hash i.ctors) (hash i.numParams)
    | .recInfo r => r.rules.foldl (fun h r => mixHash h r.rhs.hash) 7
    | c => ((c.value? (allowOpaque := true)).map Expr.hash).getD 11

def used (c : ConstantInfo) : Array Name :=
  c.type.getUsedConstants ++ match c with
    | .inductInfo i => i.ctors.toArray ++ i.all.toArray
    | .ctorInfo i => #[i.induct]
    | .recInfo r => r.rules.foldl (fun a r => a ++ r.rhs.getUsedConstants) r.all.toArray
    | c => ((c.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]

partial def closure (env : Environment) (out : IO.FS.Handle) (todo : Array Name)
    (seen : NameSet) : IO Unit := do
  let mut todo := todo
  let mut seen := seen
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | continue
    out.putStrLn s!"const\\t{{n}}\\t{{hashOf c}}\\t"
    for m in used c do
      unless seen.contains m do todo := todo.push m

end ChallengeTerms

open Elab Command in
run_cmd do
  let env ← getEnv
  let out ← IO.FS.Handle.mk "{output}" .write
  let mut todo := #[]
  for n in ([{names}] : List Name) do
    match env.find? n with
    | none => out.putStrLn s!"statement\\t{{n}}\\tmissing\\t"
    | some c =>
      let names := c.type.getUsedConstants
      todo := todo ++ names
      out.putStrLn s!"statement\\t{{n}}\\t{{hash c.levelParams}} {{c.type.hash}}\\t{{
        " ".intercalate (names.map toString).toList}}"
  ChallengeTerms.closure env out todo {{}}
  out.putStrLn "end\\t\\t\\t"
'''
MODULES = '''import Lean
import {module}

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut wanted : NameSet := {{}}
  for l in ← IO.FS.lines "{constants}" do wanted := wanted.insert l.toName
  for h : i in [0:env.header.moduleData.size] do
    for n in env.header.moduleData[i].constNames do
      if wanted.contains n then IO.println s!"declares\\t{{n}}\\t{{env.header.moduleNames[i]!}}"
'''


def lean(source):
    """Run Lean on `source` in the repository's environment."""
    with tempfile.NamedTemporaryFile('w', suffix='.lean', encoding='utf8', delete=False) as f:
        f.write(source)
    try:
        return subprocess.run(['lake', 'env', 'lean', f.name], cwd=ROOT, env=ENV,
                              capture_output=True, text=True)
    finally:
        os.unlink(f.name)


def read(module, names):
    """The hashes in `module` of the statements, with their constants, and of all they rest on."""
    fd, output = tempfile.mkstemp()
    os.close(fd)
    try:
        r = lean(LEAN.format(module=module, names=', '.join('`' + n for n in names), output=output))
        with open(output, encoding='utf8') as f:
            lines = [l.rstrip('\n').split('\t') for l in f]
    finally:
        os.unlink(output)
    if not lines or lines[-1][0] != 'end':
        sys.exit(f'check_challenge_terms: {module} cannot be read (is it built?)\n'
                 + (r.stdout + r.stderr)[-2000:])
    statements = {n: (h, set(u.split(' ')) - {''}) for k, n, h, u in lines if k == 'statement'}
    return statements, {n: h for k, n, h, _ in lines if k == 'const'}


def declaring(module, constants):
    """The modules, among those `module` imports, that declare each of the `constants`."""
    with tempfile.NamedTemporaryFile('w', encoding='utf8', delete=False) as f:
        f.write('\n'.join(constants))
    try:
        r = lean(MODULES.format(module=module, constants=f.name))
    finally:
        os.unlink(f.name)
    found = {}
    for line in r.stdout.split('\n'):
        if line.startswith('declares\t'):
            _, name, where = line.split('\t')
            found.setdefault(name, set()).add(where)
    return found


def main():
    configs = sys.argv[1:]
    if not configs or '--help' in configs or '-h' in configs:
        print(__doc__)
        return 0 if configs else 2
    bad = 0
    for path in configs:
        with open(path, encoding='utf8') as f:
            c = json.load(f)
        names = c['theorem_names']
        modules = c['challenge_module'], c['solution_module']
        (challenge, below), (solution, above) = (read(m, names) for m in modules)
        differ = [n for n in names
                  if challenge[n][0] != solution[n][0] or challenge[n][0] == 'missing']
        sides = ('challenge', challenge, solution), ('solution', solution, challenge)
        for n in differ:
            print(f'{path}: {n}: the statements differ')
            missing = [side for side, a, _ in sides if a[n][0] == 'missing']
            for side in missing:
                print(f'  missing in the {side}')
            for side, a, b in sides if not missing else ():
                for constant in sorted(a[n][1] - b[n][1]):
                    print(f'  only in the {side}: {constant}')
        constants = sorted(n for n in below.keys() & above.keys() if below[n] != above[n])
        where = [declaring(m, constants) for m in modules] if constants else []
        for n in constants:
            print(f'{path}: {n}: the constants differ')
            for side, w in zip(('challenge', 'solution'), where):
                print(f'  declared for the {side} in: ' + ', '.join(sorted(w.get(n, ()))))
        print(f'{path}: {len(names)} statement(s), {len(differ)} differ(s); '
              f'{len(below)} constant(s) below them, {len(constants)} differ(s)')
        bad += len(differ) + len(constants)
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
