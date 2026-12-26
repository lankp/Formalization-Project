#!/usr/bin/env python3
"""Lake's comparator with the kernel's part cut by constants, so that a restart costs one piece.

    comparator_pieces.py check   CONFIG DIR [N]          all of this in N pieces (12); again: goes on where it stopped

    comparator_pieces.py export  CONFIG DIR              the two exports, as the comparator makes them
    comparator_pieces.py compare CONFIG DIR              statements and axioms, by the comparator itself
    comparator_pieces.py plan    CONFIG DIR N [--cost COST]   N pieces, written to DIR/pieces.txt
    comparator_pieces.py run     CONFIG DIR [K...]       the pieces (all, or those named), one after the other
    comparator_pieces.py report  CONFIG DIR [CONFIG...]  whether every constant has been checked
    comparator_pieces.py joint   JOINT CONFIG...         one configuration JOINT for all statements of several
    comparator_pieces.py paper   JOINT DIR CONFIG D      the same for the modules of CONFIG alone
    comparator_pieces.py --self-test

All commands run at the root of the built tree; DIR is a new folder, for example `.scratch/pieces/GL26`.  A single run of
Lake's comparator on a large configuration takes many hours and is lost when it is interrupted; here an interruption
costs one piece.

An export lists the constants D_1, ..., D_n on which the statements and their proofs rest, each after those it
uses.  Piece k is an interval of them, the piece's own constants.  Its file is the export with two changes: a theorem
outside the interval stands as an axiom with the same type, and what the piece's own constants no longer reach is left
out.  Lean's `leanchecker`, unchanged, checks this file.  Definitions and inductive types keep their bodies, so those a
piece reaches are checked in it as well, except the definitions that DIR/closed.txt closes for a piece (below).

What this gives.  Every command that reads the export verifies that each constant uses only itself (an inductive type)
or earlier ones, that no name occurs twice and that none is unsafe or partial (the checker skips these); `report`
verifies that the accepted intervals cover 1, ..., n.  Suppose all pieces are accepted.  By induction on i, D_1, ...,
D_i is a well-typed environment: D_i was checked over a part of D_1, ..., D_{i-1} that contains all it uses, where some
theorems, and the closed definitions, were axioms; giving these their proofs and bodies, and adding the other
constants, only adds definitional equalities.  So the conclusion is that of one run: every constant is type-correct
over the three axioms.  The converse can fail: if a proof needs the kernel to unfold a theorem, its piece is rejected
although one run accepts.  Such a rejection says nothing against the proof: name the theorem in DIR/keep.txt, one name
per line, and it keeps its proof in every piece.  Neither does a rejection "unknown constant String.ofList" or
"Char.ofNat": the checker does not count these among what a string literal uses, and may add them too late.

A definition can be closed for a piece: a line "LO HI NAME" of DIR/closed.txt lets the definition NAME stand as an
axiom with the same type in the piece LO HI.  This helps where the kernel unfolds what it need not: a module of Lean's
module system is compiled with the bodies of other modules' definitions hidden unless they are exposed, and an export
shows them all.  Only a definition can be closed, not a theorem (it is assumed anyway), an inductive type, a
constructor or a recursor, none of the piece's own constants or of keep.txt, and none that the kernel treats by its
name.  `run` passes over a piece as long as no other accepted piece has the closed definition among its own constants,
where it stands with its body, and `report` counts the piece only then; the closed names are in the piece's line of the
record.  A piece that needs a body it has not is rejected, which says nothing against the proof: take the name out of
closed.txt.

`compare` runs `lake comparator` on the two exports and stops it at the line "Running Lean default kernel on
solution", which it prints after it has compared the statements, with all they rest on, and the axioms.  Once it
has accepted, DIR/challenge.ndjson may be deleted.

Different configurations of one tier rest mostly on the same constants.  `joint` writes one configuration with the
statements of all of them; `export` then loads the modules of all together, and each constant is checked once.
`report` needs the configurations after DIR and refuses if `joint` gives another file for them.  What the verdict
on JOINT says: every statement of each configuration, as its challenge states it, has a proof in the joint
environment, type-correct over the three axioms.  It does not say that each configuration alone is accepted: Lean lets
two modules declare a theorem with the same name and type and keeps one, so a proof may use another paper's
module, and a statement missing in its own solution module is not noticed; `scripts/check_preprints.py` checks
that each solution declares exactly its statements.
`paper` closes this gap for one configuration, with its own exports in D and `compare` accepted there. It compares each
constant of its own solution export with the joint one: name, universe parameters, type and value, up to the names of
bound variables and the kind of their brackets, which the kernel ignores (the exporter writes for equal expressions the
one it met first). Those that agree have been checked by the pieces of JOINT. The others are checked in one more piece,
from the paper's own export with the remaining theorems as axioms: those the joint export has not; the theorems it has
with the same type and another proof; and, if a definition, an inductive type or the type of a theorem differs, this
one and every constant whose check may see it. By induction along the paper's own list, whose order is verified: a
constant that is not in this piece was checked over constants which agree (a closed definition: in type and body,
though only its type was used), or are theorems with the same type; whatever proof these have, two proofs of one
proposition are equal for the kernel. A constant of this piece was checked over earlier ones of the paper's own list.
The axioms are those `compare` has accepted for the paper. So all of the paper's own constants are type-correct over
the three axioms, in the paper's own environment or, where a joint piece looked into a proof that the paper has not, in
that environment with this proof and what it uses added (under new names where a name is taken). So every statement of
the paper is proved over the three axioms; that one run on the paper's own export would accept is not claimed. The two
exports number names, levels and expressions differently; so entries are compared by hashes (128 bits) in which every
number is replaced by the hash of what it stands for.

`paper` refuses exports of a build other than the joint one's; where the builds are not recorded it says so.

`export` and `check` go on only if Lake finds the modules of the statements and the solutions up to date, because the
exporter reads the compiled files; `check` also stops if they were compiled from something else than at the export.

What is recorded, in DIR/verdicts.tsv: the commit at the time of `export`, the hashes of CONFIG, of the two exports and
of the checker with the libraries of Lean, the interval, the hash of the piece's file, the outcome, the times, the
peak of memory and the closed definitions.  `report` reads the export again and accepts only lines with the present
hashes; `run` and `report` hash the bytes they read.  Trusted beyond a run of the comparator: this file, for the order,
the replacement and the cover.

Pieces can run at the same time: `run` with different numbers in one DIR, two at a time in 16 GB of memory with swap, or on
several machines whose solution exports have the same hash; the lines of all verdicts.tsv then go into one file.

Tried on [GL26b], third tier: AxiomMath's `relativelyPerfectComplexes_filteredColimit`, for which the kernel needs
more than 6 GB above the loaded library when it sees all proofs, takes 48 s and 1.9 GB as a piece of its own.

Tried on [LP26] in the first tier (30 statements, 9 740 constants): four pieces, accepted in 3 to 5 s each with
138 MB, like the one run; `compare` fails when a statement of the challenge is changed.
"""
import array
import contextlib
import ctypes
import glob
import hashlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

NONE = 0xFFFFFFFF
NUMBER = re.compile(rb"\d+")
# `primitiveTargets` and `builtinTargets` of Lake's `CLI/Check.lean`; `compare` fails if one is missing.
PRIMITIVE = """Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor
Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam
semiOutParam outParam""".split()
QUOT = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]


def config(path):
    with open(path, encoding="utf-8") as h:
        return json.load(h)


def no_huge_pages():
    """For the checker's process: huge pages would let its memory grow (`prctl(PR_SET_THP_DISABLE)`)."""
    ctypes.CDLL(None).prctl(41, 1, 0, 0, 0)


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 22), b""):
            h.update(b)
    return h.hexdigest()


class Export:
    """The expressions of an export as a graph, and its constants in order."""

    def __init__(self, path):
        self.path = path
        self.a, self.b, self.third = array.array("I"), array.array("I"), {}
        self.uses = {}        # expression -> the name (number) of the constant or structure in it
        self.names = {0: ""}
        self.decls = []       # (kind, names declared, expressions of types, of values, first own expression)
        self.where = {}       # name (number) -> position in `decls`
        self.hash = ""        # of the bytes read
        self.read()

    def add(self, line, i, a=NONE, b=NONE):
        if i != len(self.a):
            sys.exit(f"expression {i} out of order: {line[:200]}")
        for x in (a, b):
            if x != NONE and x >= i:
                sys.exit(f"expression {i} uses a later one")
        self.a.append(a)
        self.b.append(b)

    def read(self):
        pending, before = set(), 0       # names used in expressions and not yet declared
        digest = hashlib.sha256()
        with open(self.path, "rb") as f:
            for line in f:
                digest.update(line)
                if line.startswith(b'{"app"'):
                    arg, fn, i = map(int, NUMBER.findall(line))
                    self.add(line, i, fn, arg)
                    continue
                if line.startswith(b'{"forallE"'):
                    body, _, typ, i = map(int, NUMBER.findall(line))
                    self.add(line, i, typ, body)
                    continue
                if line.startswith(b'{"ie"') and b',"lam":{' in line:
                    i, body, _, typ = map(int, NUMBER.findall(line))
                    self.add(line, i, typ, body)
                    continue
                d = json.loads(line)
                if "in" in d:
                    s = d.get("str") or d["num"]
                    pre = self.names[s["pre"]]
                    last = s["str"] if "str" in s else str(s["i"])
                    self.names[d["in"]] = f"{pre}.{last}" if pre else last
                elif "ie" in d:
                    i, args = d["ie"], ()
                    if "const" in d or "proj" in d:
                        n = d["const"]["name"] if "const" in d else d["proj"]["typeName"]
                        self.uses[i] = n
                        if n not in self.where:
                            pending.add(n)
                        args = () if "const" in d else (d["proj"]["struct"],)
                    elif "letE" in d:
                        args = (d["letE"]["type"], d["letE"]["value"])
                        self.third[i] = d["letE"]["body"]
                        if self.third[i] >= i:
                            sys.exit(f"expression {i} uses a later one")
                    elif not ({"bvar", "sort", "natVal", "strVal"} & d.keys()):
                        sys.exit(f"unknown expression: {line[:200]}")
                    self.add(line, i, *args)
                elif "il" in d or "meta" in d:
                    continue
                else:
                    (kind, c), = d.items()
                    if kind == "inductive":
                        parts = c["types"] + c["ctors"] + c["recs"]
                        own = [p["name"] for p in parts]
                        types = [p["type"] for p in parts] + [r["rhs"] for p in c["recs"] for r in p["rules"]]
                        values = []
                    elif kind in ("def", "thm", "opaque", "axiom", "quot"):
                        own, types, values = [c["name"]], [c["type"]], [c["value"]] if "value" in c else []
                    else:
                        sys.exit(f"unknown line: {line[:200]}")
                    if c.get("safety", "safe") != "safe" or any(x.get("isUnsafe") for x in [c] + (
                            parts if kind == "inductive" else [])):
                        sys.exit(f"unsafe or partial, which the checker skips: {self.names[own[0]]}")
                    for n in own:
                        if n in self.where:
                            sys.exit(f"declared twice: {self.names[n]}")
                        self.where[n] = len(self.decls)
                    late = pending - (set(own) if kind == "inductive" else set())
                    if late:
                        sys.exit(f"{self.names[own[0]]} comes before what it uses: "
                                 + ", ".join(self.names[n] for n in sorted(late)[:5]))
                    pending = set()
                    self.decls.append((kind, own, types, values, before))
                    before = len(self.a)
        self.hash = digest.hexdigest()
        if pending:
            sys.exit("not declared: " + ", ".join(self.names[n] for n in sorted(pending)[:5]))
        if len(set(self.names.values())) != len(self.names):
            seen, twice = set(), []
            for n in self.where:
                if self.names[n] in seen:
                    twice.append(self.names[n])
                seen.add(self.names[n])
            if twice:
                sys.exit(f"declared twice: {twice[:5]}")

    def position(self, name):
        if not hasattr(self, "by_name"):
            self.by_name = {self.names[n]: p for n, p in self.where.items()}
        return self.by_name.get(name)

    def reach(self, whole, also, closed=frozenset()):
        """Marks of the expressions, and the positions reached, from the constants `whole` (a set) with their
        values and `also`; elsewhere a theorem, and each constant of `closed`, counts with its type only."""
        marks, seen, todo, stack = bytearray(len(self.a)), set(), list(whole) + list(also), []
        a, b, third, uses, where = self.a, self.b, self.third, self.uses, self.where
        while todo:
            p = todo.pop()
            if p in seen:
                continue
            seen.add(p)
            kind, _, types, values, _ = self.decls[p]
            stack.extend(types)
            if p in whole or kind != "thm" and p not in closed:
                stack.extend(values)
            while stack:
                e = stack.pop()
                if marks[e]:
                    continue
                marks[e] = 1
                if a[e] != NONE:
                    stack.append(a[e])
                    if b[e] != NONE:
                        stack.append(b[e])
                        if e in third:
                            stack.append(third[e])
                if e in uses:
                    todo.append(where[uses[e]])
        return marks, seen


    def affected(self, changed):
        """The positions of the constants whose check may see one of `changed`: directly, or through the type of a
        theorem, or through the type or value of another constant.  One pass, since each uses only earlier ones."""
        flags, seen, found = bytearray(len(self.a) + 1), set(changed), set(changed)
        a, b, third, uses, where = self.a, self.b, self.third, self.uses, self.where
        ends = [d[4] for d in self.decls[1:]] + [len(a)]
        for p, (kind, _, types, values, start) in enumerate(self.decls):
            for _ in range(2):
                for e in range(start, ends[p]):
                    if (a[e] != NONE and flags[a[e]] or b[e] != NONE and flags[b[e]] or e in third and flags[third[e]]
                            or e in uses and where[uses[e]] in seen):
                        flags[e] = 1
                in_type, in_value = any(flags[e] for e in types), any(flags[e] for e in values)
                if in_type or in_value:
                    found.add(p)
                if in_type or in_value and kind != "thm":
                    seen.add(p)
                if kind != "inductive" or p not in seen:
                    break           # else once more: an inductive type occurs in its own entry, and later ones share
        return found


def base(ex, conf):
    """The constants that every piece keeps: those the comparator exports whatever the statements are."""
    found = [ex.position(n) for n in PRIMITIVE + QUOT + config(conf)["permitted_axioms"]]
    return {p for p in found if p is not None}


def closable(ex, conf, lo, hi, keep, names):
    """The positions of the definitions `names`, to be closed in the piece lo, ..., hi - 1.  Ends the program if one of
    them is not a definition that comes before the piece, or is one that has to keep its body."""
    found = set()
    for n in names:
        p = ex.position(n)
        wrong = ("is not in the export" if p is None else "is not a definition" if ex.decls[p][0] != "def" else
                 "is one of the piece's own constants" if lo <= p < hi else "comes after the piece" if p >= hi else
                 "is in keep.txt" if n in keep else "is known to the kernel by its name" if p in base(ex, conf) else "")
        if wrong:
            sys.exit(f"closed.txt, piece {lo} {hi}: {n} {wrong}")
        found.add(p)
    return found


def write_piece(ex, conf, lo, hi, keep, target, closed=()):
    """The export with the constants lo, ..., hi - 1 whole and the definitions `closed` with their types only; how many
    constants it has, and how many theorems are assumed."""
    if missing := [n for n in keep if ex.position(n) is None]:
        sys.exit("keep.txt names constants that the export does not have: " + ", ".join(missing))
    whole, shut = set(range(lo, hi)) | {ex.position(n) for n in keep}, closable(ex, conf, lo, hi, keep, closed)
    marks, seen = ex.reach(whole, base(ex, conf), shut)
    if unused := [n for n in closed if ex.position(n) not in seen]:
        sys.exit(f"closed.txt, piece {lo} {hi}: the piece does not use " + ", ".join(unused))
    position = assumed = 0
    digest = hashlib.sha256()
    with open(ex.path, "rb") as f, open(target, "wb") as o:
        for line in f:
            digest.update(line)
            if line.startswith((b'{"app"', b'{"forallE"', b'{"const"')):
                i = int(line[line.rindex(b":") + 1:line.rindex(b"}")])
            elif line.startswith(b'{"ie"'):
                i = int(line[6:line.index(b",")])
            elif line.startswith((b'{"in"', b'{"il"', b'{"meta"')):
                o.write(line)
                continue
            else:
                d = json.loads(line)
                if "ie" not in d:
                    if "in" in d or "il" in d:
                        o.write(line)
                        continue
                    if position in seen:
                        if "thm" in d and position not in whole or position in shut:
                            (kind, t), = d.items()
                            assumed += kind == "thm"
                            line = json.dumps({"axiom": {"isUnsafe": False, "levelParams": t["levelParams"],
                                                         "name": t["name"], "type": t["type"]}},
                                              separators=(",", ":")).encode() + b"\n"
                        o.write(line)
                    position += 1
                    continue
                i = d["ie"]
            if marks[i]:
                o.write(line)
    if digest.hexdigest() != ex.hash:
        sys.exit(f"{ex.path} changed while it was read")
    return len(seen), assumed


def cut(weights, n):
    """n intervals of about the same weight."""
    total, bounds, sum_ = sum(weights), [0], 0
    for i, w in enumerate(weights):
        sum_ += w
        if len(bounds) < n and sum_ >= total * len(bounds) / n and i + 1 < len(weights):
            bounds.append(i + 1)
    return list(zip(bounds, bounds[1:] + [len(weights)]))


def weights(ex, cost):
    size = [d[4] for d in ex.decls] + [len(ex.a)]
    own = [1 + y - x for x, y in zip(size, size[1:])]
    if not cost:
        return own
    with open(cost, encoding="utf-8") as h:
        seconds = {n: float(s) for s, n in (l.rstrip("\n").split("\t") for l in h if l.strip() and l[0] != "#")}
    rest = sum(seconds.values()) / 4 / sum(own)      # what no sample named
    return [w * rest + sum(seconds.get(ex.names[n], 0) for n in d[1]) for w, d in zip(own, ex.decls)]


def checker():
    """The path of `leanchecker` in the toolchain of the tree."""
    if not shutil.which("lean"):
        sys.exit("`lean` is not in the PATH; with elan: export PATH=$HOME/.elan/bin:$PATH")
    prefix = subprocess.run(["lean", "--print-prefix"], capture_output=True, text=True, check=True).stdout.strip()
    return os.path.join(prefix, "bin", "leanchecker")


def kernel_hash():
    """The hash of the checker with the libraries of Lean it is linked to: the kernel is in one of them."""
    program = checker()
    lib = os.path.join(os.path.dirname(os.path.dirname(program)), "lib", "lean")
    files = [program] + sorted(glob.glob(f"{lib}/lib*shared*.so"))
    if len(files) < 2:
        sys.exit(f"no shared library in {lib}")
    return hashlib.sha256("".join(sha(f) for f in files).encode()).hexdigest()


def commit():
    """The commit of the tree, with a note if files have changed."""
    git = lambda *a: subprocess.run(("git",) + a, capture_output=True, text=True, check=True).stdout.strip()
    try:
        return git("rev-parse", "HEAD") + (" with changed files" if git("status", "--porcelain", "-uno") else "")
    except (OSError, subprocess.CalledProcessError):
        return "no commit known"


def compiled(conf):
    """Lake's hashes of all that the statements' and the solutions' modules were compiled from.  Ends the program
    if one of them is not up to date: the exporter reads the compiled files, whatever the text says."""
    c, found = config(conf), {}
    modules = c["challenge_module"].split() + c["solution_module"].split()
    r = subprocess.run(["lake", "build", "--no-build"] + modules, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       text=True)
    if r.returncode:
        sys.exit(r.stdout[-2000:] + "\nnot up to date; first run: lake build " + " ".join(modules))
    for m in modules:
        with open(f".lake/build/lib/lean/{m.replace('.', '/')}.trace", encoding="utf-8") as h:
            found[m] = json.load(h)["depHash"]
    return found


def key(conf, d):
    with open(f"{d}/hashes.json", encoding="utf-8") as h:
        k = json.load(h)
    if k["config"] != sha(conf):
        sys.exit("the exports are of another configuration")
    found = [k.get("commit") or commit()] + [k[m][:16] for m in ("config", "challenge", "solution")] + [kernel_hash()[:16]]
    for m in ("challenge", "solution"):
        path = f"{d}/{m}.ndjson"
        if m == "challenge" and not os.path.exists(path) and any(
                r.split("\t")[1:7] == found[1:] + ["compare", "accepted"] for r in lines(f"{d}/verdicts.tsv")):
            continue
        s = os.stat(path)
        if [s.st_size, s.st_mtime_ns] != k[m + "_file"]:
            sys.exit(f"{path} has changed since `export`")
    return found


def lines(path):
    if not os.path.exists(path):
        return []
    with open(path, encoding="utf-8") as h:
        return [l.rstrip("\n") for l in h if l.strip() and not l.startswith("#")]


def record(d, row):
    with open(f"{d}/verdicts.tsv", "a", encoding="utf-8") as h:
        h.write("\t".join(map(str, row)) + "\n")
    print(*row[5:], flush=True)


def export(conf, d):
    os.makedirs(d, exist_ok=True)
    c = config(conf)
    targets = QUOT + c["theorem_names"] + c["permitted_axioms"] + PRIMITIVE
    exporter = checker().replace("leanchecker", "leanexport")
    hashes = {"commit": commit(), "config": sha(conf), "compiled": compiled(conf)}
    for m in ("challenge", "solution"):
        path = f"{d}/{m}.ndjson"
        with open(path, "wb") as o:
            subprocess.run(["lake", "env", exporter] + c[m + "_module"].split() + ["--"] + targets, stdout=o, check=True,
                           env=dict(os.environ, LEAN_ABORT_ON_PANIC="1"))
        s = os.stat(path)
        hashes[m], hashes[m + "_file"] = sha(path), [s.st_size, s.st_mtime_ns]
        print(m, hashes[m], f"{s.st_size >> 20} MB", flush=True)
    if hashes["compiled"] != compiled(conf):
        sys.exit("the modules were compiled again during the export")
    with open(f"{d}/hashes.json", "w", encoding="utf-8") as h:
        json.dump(hashes, h, indent=1)


def joint_text(confs):
    """The configuration with the modules and the statements of several; the axioms must be the same."""
    cs = [config(c) for c in confs]
    if len(cs) < 2:
        sys.exit("a joint configuration needs two or more configurations")
    names = [n for c in cs for n in c["theorem_names"]]
    if len(set(names)) != len(names):
        sys.exit("a statement is in two configurations")
    if len({tuple(sorted(c["permitted_axioms"])) for c in cs}) != 1 or any(
            set(c) != {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"} for c in cs):
        sys.exit("the configurations differ in more than modules and statements")
    return json.dumps({"challenge_module": " ".join(c["challenge_module"] for c in cs),
                       "solution_module": " ".join(c["solution_module"] for c in cs),
                       "theorem_names": names, "permitted_axioms": cs[0]["permitted_axioms"]}, indent=2)


def joint(target, confs):
    text = joint_text(confs)
    if os.path.exists(target):
        sys.exit(f"{target} exists already")
    os.makedirs(os.path.dirname(os.path.abspath(target)), exist_ok=True)
    with open(target, "w", encoding="utf-8") as h:
        h.write(text)
    print(target, len(json.loads(text)["theorem_names"]), "statements", sha(target)[:16])


def compare(conf, d):
    k = key(conf, d)
    p = subprocess.Popen(["stdbuf", "-oL", "lake", "comparator", "--config", conf,
                          "--challenge-from-export", f"{d}/challenge.ndjson",
                          "--solution-from-export", f"{d}/solution.ndjson"],
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, start_new_session=True)
    good, said = False, []
    for line in p.stdout:
        said.append(line)
        if line.startswith("Running Lean default kernel on solution"):
            good = True
            os.killpg(p.pid, 15)
            break
    p.wait()
    with open(f"{d}/compare.log", "w", encoding="utf-8") as h:
        h.writelines(said)
    if k != key(conf, d) or any(sha(f"{d}/{m}.ndjson")[:16] != h for m, h in zip(("challenge", "solution"), k[2:4])):
        sys.exit("an export changed during the comparison")
    record(d, k + ["compare", "accepted" if good else "failed", time.strftime("%FT%TZ", time.gmtime())])
    return 0 if good else 1


def load(d, k):
    """The solution export, whose bytes must have the hash that `export` recorded."""
    ex = Export(f"{d}/solution.ndjson")
    if ex.hash[:16] != k[3]:
        sys.exit(f"{d}/solution.ndjson is not the file that `export` wrote")
    return ex


NAMES = {"name", "pre", "typeName", "all", "ctors", "levelParams", "induct", "ctor", "param"}
LEVELS = {"us", "succ", "max", "imax", "sort"}
EXPRESSIONS = {"type", "value", "body", "fn", "arg", "struct", "rhs"}
NUMBERS = {"idx", "i", "numParams", "numIndices", "numMotives", "numMinors", "numFields", "numNested", "nfields", "cidx",
           "bvar", "regular"}


def entries(path, expected):
    """The constants of an export, as name -> hashes of the entry without its numbering: of the whole, and for a
    theorem also of its universe parameters and type (else None)."""
    h16 = lambda b: hashlib.blake2b(b, digest_size=16).digest()
    names, levels, exprs, text, found = {0: h16(b"anonymous")}, {0: h16(b"zero")}, bytearray(), {0: ""}, {}
    whole = hashlib.sha256()

    def plain(x, k):
        if isinstance(x, dict):
            return {i: plain(y, i) for i, y in x.items()}
        if isinstance(x, list):
            return [plain(y, k) for y in x]
        if isinstance(x, bool) or not isinstance(x, int) or k in NUMBERS:
            return x
        if k in NAMES:
            return names[x].hex()
        if k in LEVELS:
            return levels[x].hex()
        if k in EXPRESSIONS and 16 * x < len(exprs):
            return exprs[16 * x:16 * x + 16].hex()
        sys.exit(f"{path}: unknown number {k}")

    with open(path, "rb") as f:
        for line in f:
            whole.update(line)
            if line.startswith(b'{"app"'):
                a, b, _ = map(int, NUMBER.findall(line))
                exprs += h16(b"app" + exprs[16 * b:16 * b + 16] + exprs[16 * a:16 * a + 16])
                continue
            forall = line.startswith(b'{"forallE"')
            if forall or line.startswith(b'{"ie"') and b',"lam":{' in line:
                n = list(map(int, NUMBER.findall(line)))
                body, _, typ = n[:3] if forall else n[1:]
                exprs += h16((b"forall" if forall else b"lam") + exprs[16 * typ:16 * typ + 16]
                             + exprs[16 * body:16 * body + 16])
                continue
            d = json.loads(line)
            if "meta" in d:
                continue
            number = next(((d.pop(k), k) for k in ("in", "il", "ie") if k in d), None)
            if "letE" in d:
                del d["letE"]["name"]
            value = h16(json.dumps(plain(d, ""), sort_keys=True).encode())
            if number is None:
                (kind, c), = d.items()
                typed = kind == "thm" and h16(json.dumps(
                    plain({"levelParams": c["levelParams"], "type": c["type"]}, "")).encode()) or None
                for n in ([p["name"] for p in c["types"] + c["ctors"] + c["recs"]] if "types" in c else [c["name"]]):
                    found[text[n]] = value, typed
            elif number[1] == "in":
                names[number[0]] = value
                x = d.get("str") or d["num"]
                pre, last = text[x["pre"]], x["str"] if "str" in x else str(x["i"])
                text[number[0]] = f"{pre}.{last}" if pre else last
            elif number[1] == "il":
                levels[number[0]] = value
            else:
                exprs += value
    if whole.hexdigest()[:16] != expected:
        sys.exit(f"{path} is not the file that `export` wrote")
    return found


def same_build(conf, d, single, own):
    """Ends the program if the exports of `single` in `own` and of `conf` in `d` are of different builds; what is
    recorded about it."""
    found = []
    for x in (d, own):
        with open(f"{x}/hashes.json", encoding="utf-8") as h:
            found.append(json.load(h))
    c = config(single)
    modules = c["challenge_module"].split() + c["solution_module"].split()
    if all("compiled" in x for x in found):
        if any(found[0]["compiled"].get(m) != found[1]["compiled"].get(m) for m in modules):
            sys.exit(f"the exports of {single} are of another build than those of {conf}")
        return "of the same build"
    if all("commit" in x for x in found):
        if found[0]["commit"] != found[1]["commit"]:
            sys.exit(f"the exports of {single} are of commit {found[1]['commit']}, those of {conf} of {found[0]['commit']}")
        return f"of the same commit {found[0]['commit']}, builds not recorded"
    return "builds not recorded"


def paper(conf, d, single, own):
    k, one = key(conf, d), key(single, own)
    if one[4] != k[4] or not set(config(single)["theorem_names"]) <= set(config(conf)["theorem_names"]):
        sys.exit(f"{single} is not a part of {conf}, or the checker is another one")
    if not any(x.split("\t")[1:7] == one[1:] + ["compare", "accepted"] for x in lines(f"{own}/verdicts.tsv")):
        sys.exit(f"`compare` has not accepted {single}")
    builds = same_build(conf, d, single, own)
    mine, all_ = entries(f"{own}/solution.ndjson", one[3]), entries(f"{d}/solution.ndjson", k[3])
    differ = {n for n, h in mine.items() if n in all_ and all_[n][0] != h[0]}
    missing = mine.keys() - all_.keys()
    changed = {n for n in differ if mine[n][1] is None or mine[n][1] != all_[n][1]}
    if basic := changed & set(PRIMITIVE + QUOT + ["Eq", "Bool"]):
        sys.exit("differ, and the kernel uses them without naming them: " + " ".join(sorted(basic)))
    other, count = sorted(differ | missing), len(mine)
    del mine, all_
    print("".join(f"  {'missing' if n in missing else 'differs'}: {n}\n" for n in other), end="", flush=True)
    ex = load(own, one)  # closed, in order, no name twice; `run` and `report` read the joint export in the same way
    above = ex.affected({ex.position(n) for n in changed}) if changed else set()
    outcome, details = "accepted", []
    if other:
        whole = above | {ex.position(n) for n in other}
        part = os.path.abspath(f"{own}/other.ndjson")
        size, assumed = write_piece(ex, single, 0, 0, [ex.names[ex.decls[p][1][0]] for p in whole], part)
        del ex
        outcome, digest, seconds, peak = check(part, f"{own}/other.log")
        details = [digest, f"{len(whole)} constants checked from its own export, {size} in the file, {assumed} theorems "
                   f"assumed, {seconds:.0f} s kernel, {peak} MB", "differ or missing: " + " ".join(other)]
    record(d, k + [f"paper {one[1]}", outcome, single, f"solution export {one[3]}, {builds}",
                   f"{count} names, {len(missing)} not in the joint export, {len(differ)} with another entry there, of "
                   f"which {len(changed)} differ in more than a proof"] + details + [time.strftime("%FT%TZ", time.gmtime())])
    return outcome != "accepted"


def pieces(d):
    if not os.path.exists(f"{d}/pieces.txt"):
        sys.exit("no pieces.txt: run `plan`")
    return [tuple(map(int, l.split())) for l in lines(f"{d}/pieces.txt")]


def check(part, log):
    """The checker on a file, which is deleted: outcome, hash of the file, seconds, peak of memory in MB."""
    digest, begin, peak = sha(part)[:16], time.time(), 0
    with open(log, "w", encoding="utf-8") as h:
        p = subprocess.Popen([checker(), "--from-export", part], stdout=h, stderr=h,
                             preexec_fn=no_huge_pages, env=dict(os.environ, LEAN_ABORT_ON_PANIC="1"))
        while p.poll() is None:
            try:
                with open(f"/proc/{p.pid}/status", encoding="utf-8") as s:
                    v = re.findall(r"^Vm(?:RSS|Swap):\s+(\d+)", s.read(), re.M)
                peak = max(peak, sum(map(int, v)) // 1024)
            except OSError:
                pass
            time.sleep(1)
    with open(log, encoding="utf-8") as h:
        good = p.returncode == 0 and "Lean default kernel accepts the solution" in h.read()
    os.unlink(part)
    return ("accepted" if good else f"stopped by signal {-p.returncode}, no verdict" if p.returncode < 0
            else "rejected", digest, time.time() - begin, peak)


def closed_in(d, lo, hi):
    """The definitions that closed.txt closes for the piece lo, ..., hi - 1."""
    rows = [l.split(None, 2) for l in lines(f"{d}/closed.txt")]
    if wrong := [r for r in rows if len(r) != 3 or not (r[0] + r[1]).isdigit()]:
        sys.exit(f"{d}/closed.txt: not a line `LO HI NAME`: {' '.join(wrong[0])}")
    if other := [r for r in rows if (int(r[0]), int(r[1])) not in pieces(d)]:
        sys.exit(f"{d}/closed.txt: {other[0][0]} {other[0][1]} is not in pieces.txt")
    return sorted({r[2] for r in rows if (int(r[0]), int(r[1])) == (lo, hi)})


def verdicts(d, k):
    """The accepted pieces of the present exports: (lo, hi, closed definitions)."""
    found = []
    for r in (r.split("\t") for r in lines(f"{d}/verdicts.tsv")):
        if r[1:5] == k[1:5] and r[6] == "accepted" and r[5][0].isdigit():
            lo, hi = map(int, r[5].split())
            found.append((lo, hi, sum((json.loads(x[8:]) for x in r[7:] if x.startswith("closed: ")), [])))
    return found


def open_elsewhere(ex, names, accepted):
    """The definitions `names` that no accepted piece has among its own constants."""
    return [n for n in names if not any(lo <= ex.position(n) < hi for lo, hi, _ in accepted)]


def counted(ex, conf, accepted):
    """The accepted pieces that count: each definition closed in them is one that may be closed there, and stands with its
    body in an accepted piece that has it among its own constants."""
    found = []
    for lo, hi, names in accepted:
        closable(ex, conf, lo, hi, [], names)
        if rest := open_elsewhere(ex, names, accepted):
            print(f"constants {lo} to {hi - 1}: not counted, closed there and not accepted with a body: {' '.join(rest)}")
        else:
            found.append((lo, hi, names))
    return found


def run_piece(conf, d, k, lo, hi):
    start = time.time()
    ex, closed = load(d, k), closed_in(d, lo, hi)
    if pieces(d)[-1][1] != len(ex.decls):
        sys.exit("pieces.txt is of another export: run `plan` again")
    closable(ex, conf, lo, hi, lines(f"{d}/keep.txt"), closed)
    if rest := open_elsewhere(ex, closed, verdicts(d, k)):
        print(lo, hi, "not run; first run the pieces of the definitions closed in it:", ", ".join(rest), flush=True)
        return False
    part = os.path.abspath(f"{d}/piece-{lo}-{hi}.ndjson")
    count, assumed = write_piece(ex, conf, lo, hi, lines(f"{d}/keep.txt"), part, closed)
    del ex
    begin, size = time.time(), os.path.getsize(part) >> 20
    outcome, digest, seconds, peak = check(part, f"{d}/piece-{lo}-{hi}.log")
    record(d, k + [f"{lo} {hi}", outcome, digest, f"{hi - lo} own constants, {count} in the file ({size} MB), "
                   f"{assumed} theorems assumed", f"{begin - start:.0f} s to write", f"{seconds:.0f} s kernel",
                   f"{peak} MB"] + ["closed: " + json.dumps(closed, ensure_ascii=False)] * bool(closed)
           + [time.strftime("%FT%TZ", time.gmtime())])
    return outcome == "accepted"


def plan(conf, d, n, cost):
    k = key(conf, d)
    ex = load(d, k)
    w = weights(ex, cost)
    parts = cut(w, n)
    with open(f"{d}/pieces.txt", "w", encoding="utf-8") as h:
        h.write(f"# {conf}, solution export {k[3]}: {len(ex.decls)} constants\n")
        h.writelines(f"{lo} {hi}\n" for lo, hi in parts)
    for lo, hi in parts:
        print(lo, hi, f"{100 * sum(w[lo:hi]) / sum(w):.1f} %", ex.names[ex.decls[hi - 1][1][0]], flush=True)


def run(conf, d, chosen):
    k, bad = key(conf, d), 0
    for i, (lo, hi) in enumerate(pieces(d), 1):
        if chosen and str(i) not in chosen:
            continue
        rows = [r.split("\t") for r in lines(f"{d}/verdicts.tsv")]
        if any(r[1:7] == k[1:] + [f"{lo} {hi}", "accepted"] for r in rows):
            print(lo, hi, "accepted before, not run again", flush=True)
        elif not run_piece(conf, d, k, lo, hi):
            bad = 1
    return bad


def check_all(conf, d, n):
    """`export`, `compare`, `plan`, `run` and `report`, without the steps already done in `d`."""
    if not os.path.exists(f"{d}/hashes.json"):
        export(conf, d)
    k = key(conf, d)
    with open(f"{d}/hashes.json", encoding="utf-8") as h:
        if json.load(h).get("compiled") != compiled(conf):
            sys.exit(f"{d} has the exports of another build: take a new folder")
    if not any(r.split("\t")[1:7] == k[1:] + ["compare", "accepted"] for r in lines(f"{d}/verdicts.tsv")):
        if compare(conf, d):
            sys.exit(f"the comparison failed: {d}/compare.log")
    if not os.path.exists(f"{d}/pieces.txt"):
        plan(conf, d, n or 12, None)
    elif n and n != len(pieces(d)):
        print(f"{d}/pieces.txt has {len(pieces(d))} pieces already; {n} is ignored")
    run(conf, d, [])
    return report(conf, d, [])


def report(conf, d, confs):
    k = key(conf, d)
    if confs or " " in config(conf)["solution_module"]:
        with open(conf, encoding="utf-8") as h:
            if h.read() != joint_text(confs):
                sys.exit(f"{conf} is not the joint configuration of {' '.join(confs)}")
    rows = [r.split("\t") for r in lines(f"{d}/verdicts.tsv")]
    rows = [r for r in rows if r[1:5] == k[1:5]]
    good = {r[5] for r in rows if r[6] == "accepted"}
    ex = load(d, k)
    n = len(ex.decls)
    print(f"{conf}: {n} constants, solution export {k[3]}, made at commit {k[0]}")
    print("statements and axioms:", "accepted" if "compare" in good else "no verdict")
    done, valid = 0, counted(ex, conf, verdicts(d, k))
    for lo, hi in sorted((lo, hi) for lo, hi, _ in valid):
        if lo > done:
            break
        done = max(done, hi)
    for lo, hi in pieces(d):
        mine = [names for x, y, names in valid if (x, y) == (lo, hi)]
        note = "" if not mine or [] in mine else f"; closed, and accepted with a body elsewhere: {' '.join(mine[0])}"
        print(f"constants {lo} to {hi - 1}:", "accepted" + note if mine else "no verdict")
    if done < n:
        print(f"constants {done} to {n - 1} of the export are not all checked")
    okay = "compare" in good and done == n
    print("every constant is checked, all accepted" if okay else "not complete")
    for c in confs:
        last = [r for r in rows if r[5] == f"paper {sha(c)[:16]}"][-1:]
        alone = okay and last and last[0][6] == "accepted"
        print(f"{c}, {len(config(c)['theorem_names'])} statements:",
              f"accepted, with its own modules ({last[0][8]})" if alone else
              "covered by the joint verdict only" if okay else "no verdict")
    return 0 if okay else 1


def self_test():
    """A small file: every piece is accepted; with a false proof exactly its piece is rejected."""
    lean = """theorem A.one (p q : Prop) (h : p ∧ q) : q ∧ p := ⟨h.2, h.1⟩
def A.two (n : Nat) : Nat := n + n
theorem A.three (n : Nat) : A.two n = n + n := rfl
theorem A.four (p q : Prop) (h : p ∧ q) : (q ∧ p) ∧ A.two 1 = 1 + 1 := ⟨A.one p q h, A.three 1⟩
"""
    prefix = os.path.dirname(os.path.dirname(checker()))
    kernel = lambda f: subprocess.run([f"{prefix}/bin/leanchecker", "--from-export", f], capture_output=True,
                                      text=True).returncode
    with tempfile.TemporaryDirectory() as t:
        with open(f"{t}/T.lean", "w", encoding="utf-8") as h:
            h.write(lean)
        with open(f"{t}/c.json", "w", encoding="utf-8") as h:
            json.dump({"theorem_names": ["A.four"], "permitted_axioms": ["propext"]}, h)
        subprocess.run([f"{prefix}/bin/lean", "-o", "T.olean", "T.lean"], check=True, cwd=t)
        with open(f"{t}/e", "wb") as o:
            subprocess.run([f"{prefix}/bin/leanexport", "T", "--", "A.four", "propext", "Nat.add"], stdout=o,
                           check=True, env=dict(os.environ, LEAN_PATH=t, PATH=f"{prefix}/bin:{os.environ['PATH']}"))
        ex = Export(f"{t}/e")
        parts = cut(weights(ex, None), 3)
        assert parts[0][0] == 0 and parts[-1][1] == len(ex.decls)
        assert all(x[1] == y[0] for x, y in zip(parts, parts[1:]))
        four = ex.position("A.four")
        assert write_piece(ex, f"{t}/c.json", four, four + 1, [], f"{t}/p")[1] == 2      # A.one and A.three
        write_piece(ex, f"{t}/c.json", four, four + 1, ["A.one"], f"{t}/p")
        with open(f"{t}/p", encoding="utf-8") as h:
            assert sum(l.startswith('{"thm"') for l in h) == 2
        for lo, hi in parts:
            write_piece(ex, f"{t}/c.json", lo, hi, [], f"{t}/p")
            assert kernel(f"{t}/p") == 0, (lo, hi)
        before = entries(f"{t}/e", ex.hash[:16])
        assert len(before) == len(ex.where)
        # `A.three` with the proof of `A.one`: rejected in its own piece, assumed in the others
        with open(f"{t}/e", encoding="utf-8") as h:
            text = h.read().split("\n")
        at = {ex.names[json.loads(l)["thm"]["name"]]: i for i, l in enumerate(text) if l.startswith('{"thm"')}
        one, three = json.loads(text[at["A.one"]]), json.loads(text[at["A.three"]])
        three["thm"]["value"] = one["thm"]["value"]
        text[at["A.three"]] = json.dumps(three, separators=(",", ":"))
        with open(f"{t}/e", "w", encoding="utf-8") as h:
            h.write("\n".join(text))
        bad = Export(f"{t}/e")
        after = entries(f"{t}/e", bad.hash[:16])
        assert [n for n in before if after[n] != before[n]] == ["A.three"]
        assert after["A.three"][1] == before["A.three"][1] is not None and before["A.two"][1] is None
        for i in range(len(bad.decls)):
            write_piece(bad, f"{t}/c.json", i, i + 1, [], f"{t}/p")
            assert (kernel(f"{t}/p") != 0) == (bad.position("A.three") == i), i
        # a string that looks like an expression; bytes that change between reading and writing
        with open(f"{t}/e", "a", encoding="utf-8") as h:
            h.write(f'{{"ie":{len(bad.a)},"strVal":"lam"}}\n')
        lam = Export(f"{t}/e")
        with open(f"{t}/e", "a", encoding="utf-8") as h:
            h.write('{"meta":{}}\n')
        try:
            write_piece(lam, f"{t}/c.json", 0, 1, [], f"{t}/p")
            raise AssertionError("the change of the file was not seen")
        except SystemExit:
            pass
        # a theorem left out, and one declared twice
        whole = [l for l in text if l]
        i = next(i for i, l in enumerate(whole) if l.startswith('{"thm"'))
        for wrong in (whole[:i] + whole[i + 1:], whole[:i] + whole[i:i + 1] + whole[i:]):
            with open(f"{t}/e", "w", encoding="utf-8") as h:
                h.write("\n".join(wrong) + "\n")
            try:
                Export(f"{t}/e")
            except SystemExit:
                continue
            raise AssertionError("a missing or repeated theorem was not seen")
        # a constant that comes before what it uses
        moved = [l for l in text if not l.startswith('{"thm"')] + [l for l in text if l.startswith('{"thm"')][::-1]
        with open(f"{t}/e", "w", encoding="utf-8") as h:
            h.write("\n".join(l for l in moved if l))
        try:
            Export(f"{t}/e")
        except SystemExit:
            print("self-test passed")
            return 0
        raise AssertionError("the wrong order was not seen")


def self_test_paper():
    """Two modules declare `P.h`: `paper` accepts the paper's own proof, and rejects a false one and a type that the
    proof has not.  A definition that differs: the constants above it are checked again."""
    prefix = os.path.dirname(os.path.dirname(checker()))
    with tempfile.TemporaryDirectory() as t:
        env = dict(os.environ, LEAN_PATH=t, PATH=f"{prefix}/bin:{os.environ['PATH']}")

        def module(name, lean):
            with open(f"{t}/{name}.lean", "w", encoding="utf-8") as h:
                h.write(lean)
            subprocess.run([f"{prefix}/bin/lean", "-o", f"{name}.olean", f"{name}.lean"], check=True, cwd=t, env=env)

        def folder(name, modules, statements):
            os.makedirs(f"{t}/{name}")
            conf = f"{t}/{name}.json"
            if not os.path.exists(conf):
                with open(conf, "w", encoding="utf-8") as h:
                    json.dump({"challenge_module": modules[0], "solution_module": modules[0],
                               "theorem_names": statements, "permitted_axioms": ["propext"]}, h)
            for m in ("challenge", "solution"):
                with open(f"{t}/{name}/{m}.ndjson", "wb") as o:
                    subprocess.run([f"{prefix}/bin/leanexport"] + modules + ["--"] + statements + ["propext"], stdout=o,
                                   check=True, env=env)
            seal(name)

        def seal(name):
            hashes = {"config": sha(f"{t}/{name}.json")}
            for m in ("challenge", "solution"):
                st = os.stat(f"{t}/{name}/{m}.ndjson")
                hashes[m], hashes[m + "_file"] = sha(f"{t}/{name}/{m}.ndjson"), [st.st_size, st.st_mtime_ns]
            with open(f"{t}/{name}/hashes.json", "w", encoding="utf-8") as h:
                json.dump(hashes, h)
            record(f"{t}/{name}", key(f"{t}/{name}.json", f"{t}/{name}") + ["compare", "accepted"])

        try_ = lambda: paper(f"{t}/both.json", f"{t}/both", f"{t}/one.json", f"{t}/one")
        module("M", "theorem P.aux (p q : Prop) (a : p) (_ : q) : p := a\n"
               "theorem P.h (p q : Prop) (a : p) (b : q) : p := P.aux p q a b\ntheorem P.s (a : True) : True := P.h _ True a a")
        module("D", "def P.c : Nat := 2\ndef P.d : Nat := Nat.pred P.c\ntheorem P.t : P.d = 1 := rfl\n"
               "theorem P.u (p : Prop) (a : p) (_ : P.d = 1) : p := a\ninductive P.I : Nat → Prop | mk : P.I P.d\n"
               "theorem P.w : P.I 1 := P.I.mk\ntheorem P.v (p : Prop) (a : p) (_ : P.I 1) : p := a\n"
               "theorem R.s (p : Prop) (a : p) : p := P.u p (P.v p a P.w) P.t")
        module("N", "theorem P.h (p q : Prop) (a : p) (b : q) : p := (And.intro a b).1\n"
               "theorem Q.s (a : True) : True := P.h _ True a a")
        folder("one", ["M"], ["P.s"])
        folder("other", ["N"], ["Q.s"])
        confs = [f"{t}/one.json", f"{t}/other.json"]
        joint(f"{t}/both.json", confs)
        folder("both", ["M", "N"], ["P.s", "Q.s"])
        first = entries(f"{t}/both/solution.ndjson", sha(f"{t}/both/solution.ndjson")[:16])
        assert "P.aux" not in first, "the first module's proof was loaded"
        assert not try_()
        n = len(Export(f"{t}/both/solution.ndjson").decls)
        with open(f"{t}/both/pieces.txt", "w", encoding="utf-8") as h:
            h.write(f"0 {n - 1}\n{n - 1} {n}\n")

        def says():
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                report(f"{t}/both.json", f"{t}/both", confs)
            return out.getvalue().split("\n")[-3:-1]

        assert "no verdict" in says()[0]
        for lo, hi in pieces(f"{t}/both"):
            assert run_piece(f"{t}/both.json", f"{t}/both", key(f"{t}/both.json", f"{t}/both"), lo, hi)
        assert "with its own modules (solution export" in says()[0] and "joint verdict only" in says()[1]
        # exports of another build, of another commit, of the same
        def note(name, **new):
            with open(f"{t}/{name}/hashes.json", encoding="utf-8") as h:
                old = json.load(h)
            with open(f"{t}/{name}/hashes.json", "w", encoding="utf-8") as h:
                json.dump(dict(old, **new), h)

        for one, both, good in (({"commit": "x"}, {"commit": "y"}, False), ({"commit": "x"}, {"commit": "x"}, True),
                                ({"compiled": {"M": "1"}}, {"compiled": {"M": "2", "N": "3"}}, False),
                                ({"compiled": {"M": "2"}}, {}, True)):
            note("one", **one)
            note("both", **both)
            try:
                assert not try_() and good, (one, both)
            except SystemExit:
                assert not good, (one, both)
        assert "of the same build" in says()[0]
        # the paper's own proof of `P.h` false: the proof of `P.s`
        with open(f"{t}/one/solution.ndjson", encoding="utf-8") as h:
            text = h.read().split("\n")
        ex = Export(f"{t}/one/solution.ndjson")
        at = {ex.names[json.loads(l)["thm"]["name"]]: i for i, l in enumerate(text) if l.startswith('{"thm"')}
        for field in ("value", "type"):
            lines_, d = list(text), json.loads(text[at["P.h"]])
            d["thm"][field] = json.loads(text[at["P.aux"]])["thm"]["value" if field == "type" else "type"]
            lines_[at["P.h"]] = json.dumps(d, separators=(",", ":"))
            with open(f"{t}/one/solution.ndjson", "w", encoding="utf-8") as h:
                h.write("\n".join(lines_))
            seal("one")
            assert try_(), field
            assert "joint verdict only" in says()[0]
        # a definition that differs: what rests on it is checked again, `P.t` is then false, and nothing hides it
        folder("two", ["D"], ["R.s"])
        folder("all", ["D"], ["R.s"])
        again = lambda: paper(f"{t}/all.json", f"{t}/all", f"{t}/two.json", f"{t}/two")
        assert not again()
        path = f"{t}/two/solution.ndjson"
        with open(path, encoding="utf-8") as h:
            text = h.read()
        ex = Export(path)
        at = {n: ex.position(n) for n in ("P.d", "P.t", "P.u", "R.s", "P.I", "P.w", "P.v")}
        assert ex.affected({at["P.d"]}) == set(at.values()) and ex.affected({at["P.t"]}) == {at["P.t"], at["R.s"]}
        with open(path, "w", encoding="utf-8") as h:       # `P.d := P.c` in place of `Nat.pred P.c`
            for l in text.splitlines():
                if l.startswith('{"def"') and ex.names[json.loads(l)["def"]["name"]] == "P.d":
                    d = json.loads(l)
                    d["def"]["value"] = ex.b[d["def"]["value"]]
                    l = json.dumps(d, separators=(",", ":"))
                h.write(l + "\n")
        seal("two")
        assert again()
    print("self-test of `paper` passed")
    return 0


def self_test_closed():
    """A closed definition: accepted where its body is not needed, rejected where it is; refused if it must keep its body;
    counted only when a piece has accepted it with its body."""
    prefix = os.path.dirname(os.path.dirname(checker()))
    with tempfile.TemporaryDirectory() as t:
        env = dict(os.environ, LEAN_PATH=t, PATH=f"{prefix}/bin:{os.environ['PATH']}")
        conf, d = f"{t}/c.json", f"{t}/d"
        os.makedirs(d)
        with open(f"{t}/T.lean", "w", encoding="utf-8") as h:
            h.write("def C.two (n : Nat) : Nat := n + n\ntheorem C.lem : C.two 1 = 2 := rfl\n"
                    "theorem C.same (n : Nat) : C.two n = C.two n := rfl\ntheorem C.body (n : Nat) : C.two n = n + n := rfl\n"
                    "theorem C.all : C.two 1 = 2 ∧ C.two 1 = C.two 1 ∧ C.two 1 = 1 + 1 := ⟨C.lem, C.same 1, C.body 1⟩\n")
        subprocess.run([f"{prefix}/bin/lean", "-o", "T.olean", "T.lean"], check=True, cwd=t, env=env)
        with open(conf, "w", encoding="utf-8") as h:
            json.dump({"challenge_module": "T", "solution_module": "T", "theorem_names": ["C.all"],
                       "permitted_axioms": ["propext"]}, h)
        for m in ("challenge", "solution"):
            with open(f"{d}/{m}.ndjson", "wb") as o:
                subprocess.run([f"{prefix}/bin/leanexport", "T", "--", "C.all", "propext", "Nat.add"], stdout=o, check=True,
                               env=env)

        def begin(closed):
            """New folder contents: the hashes, no verdict but that of `compare`, one piece per constant from `C.two` on."""
            hashes = {"config": sha(conf)}
            for m in ("challenge", "solution"):
                st = os.stat(f"{d}/{m}.ndjson")
                hashes[m], hashes[m + "_file"] = sha(f"{d}/{m}.ndjson"), [st.st_size, st.st_mtime_ns]
            with open(f"{d}/hashes.json", "w", encoding="utf-8") as h:
                json.dump(hashes, h)
            if os.path.exists(f"{d}/verdicts.tsv"):
                os.unlink(f"{d}/verdicts.tsv")
            record(d, key(conf, d) + ["compare", "accepted"])
            ex = Export(f"{d}/solution.ndjson")
            two, n = ex.position("C.two"), len(ex.decls)
            with open(f"{d}/pieces.txt", "w", encoding="utf-8") as h:
                h.write(f"0 {two}\n" + "".join(f"{i} {i + 1}\n" for i in range(two, n)))
            with open(f"{d}/closed.txt", "w", encoding="utf-8") as h:
                h.writelines(f"{ex.position(p)} {ex.position(p) + 1} {c}\n" for p, c in closed)
            return ex

        def go(ex, name):
            p = ex.position(name)
            return run_piece(conf, d, key(conf, d), p, p + 1)

        def refused(ex, name):
            out = io.StringIO()
            try:
                with contextlib.redirect_stdout(out):
                    go(ex, name)
            except SystemExit:
                return True
            return "not run" in out.getvalue()

        def says():
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                bad = report(conf, d, [])
            return bad, out.getvalue()

        # accepted without the body, but only after the definition is accepted; the report names it
        ex = begin([("C.same", "C.two")])
        assert refused(ex, "C.same")
        assert not run(conf, d, [])
        bad, text = says()
        assert not bad and "closed, and accepted with a body elsewhere: C.two" in text
        # the same verdict without the one on the definition is not counted
        with open(f"{d}/verdicts.tsv", encoding="utf-8") as h:
            rows = h.read().splitlines(True)
        two = ex.position("C.two")
        with open(f"{d}/verdicts.tsv", "w", encoding="utf-8") as h:
            h.writelines(r for r in rows if r.split("\t")[5] != f"{two} {two + 1}")
        bad, text = says()
        assert bad and "not counted, closed there and not accepted with a body: C.two" in text
        # a proof that needs the body
        ex = begin([("C.body", "C.two")])
        assert go(ex, "C.two") and not go(ex, "C.body") and says()[0]
        # what cannot be closed: an own constant, a theorem, an inductive type, a constructor, `Nat.add`, an unknown
        # name, a constant that comes later
        for piece, name in (("C.two", "C.two"), ("C.all", "C.lem"), ("C.same", "Nat"), ("C.same", "Nat.succ"),
                            ("C.same", "Nat.add"), ("C.same", "C.no"), ("C.two", "C.all")):
            ex = begin([(piece, name)])
            assert piece == "C.two" or go(ex, "C.two")
            assert refused(ex, piece), name
        # a definition with a false body: its own piece rejects it, and no piece that closes it can run
        with open(f"{d}/solution.ndjson", encoding="utf-8") as h:
            text = h.read().splitlines()
        at = {ex.names[json.loads(l)["def"]["name"]]: i for i, l in enumerate(text) if l.startswith('{"def"')}
        wrong = json.loads(text[at["C.two"]])
        wrong["def"]["value"] = wrong["def"]["type"]
        text[at["C.two"]] = json.dumps(wrong, separators=(",", ":"))
        with open(f"{d}/solution.ndjson", "w", encoding="utf-8") as h:
            h.write("\n".join(text) + "\n")
        ex = begin([("C.same", "C.two")])
        assert not go(ex, "C.two") and refused(ex, "C.same")
    print("self-test of closed definitions passed")
    return 0


def main(a):
    if not a or a[0] in ("-h", "--help"):
        print(__doc__)
        return 0
    if a == ["--self-test"]:
        return self_test() or self_test_paper() or self_test_closed()
    if a[0] == "joint":
        joint(a[1], a[2:])
        return 0
    command, conf, d = a[:3]
    if command == "check":
        return check_all(conf, d, int(a[3]) if len(a) > 3 else None)
    if command == "export":
        export(conf, d)
        return 0
    if command == "compare":
        return compare(conf, d)
    if command == "report":
        return report(conf, d, a[3:])
    if command == "paper":
        return paper(conf, d, *a[3:5])
    if command == "plan":
        plan(conf, d, int(a[3]), a[a.index("--cost") + 1] if "--cost" in a else None)
        return 0
    if command != "run":
        sys.exit(f"unknown command {command}")
    return run(conf, d, a[3:])


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
