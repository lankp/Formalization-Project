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
    comparator_pieces.py since   CONFIG DIR OLD OLDDIR [CONFIG...] [--renamed TABLE]
                                                         what a complete record of an earlier text has checked is skipped
    comparator_pieces.py content CONFIG DIR              the hash of what the solution export says, for `gather`
    comparator_pieces.py table   CONFIG DIR [CONFIG...]  what the solution export of a complete record says, for `since`
                                                         on a machine that has not the export
    comparator_pieces.py gather  CONFIG DIR OTHER...     the records of other machines put into DIR; what is missing
    comparator_pieces.py recorded ROOT CONFIG... [--section FILE]
                                                         whether ROOT has a complete record of each, for the present text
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

scripts/comparator-closed.tsv lists the theorems known to need this, each with the definitions to close.  `plan` makes
each of them that is to be checked a piece of its own, beyond the N, and writes DIR/closed.txt anew with their lines.  A
definition that the export has not, or that the theorem does not use there, is left out.

`compare` runs `lake comparator` on the two exports and stops it at the line "Running Lean default kernel on
solution", which it prints after it has compared the statements, with all they rest on, and the axioms.  Once it
has accepted, DIR/challenge.ndjson may be deleted, and DIR/solution.ndjson packed with `gzip`: the commands that read it
take DIR/solution.ndjson.gz if the file itself is missing, and compare the hash of the unpacked bytes.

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

`since` is for a new text, or a further paper, most of whose constants an earlier record OLD, OLDDIR has checked (the
CONFIGs are those of OLD, if it is a joint one).  It runs between `compare` and `plan`, and needs the solution exports of
both.  A constant of the new export is skipped if the old export has an entry of the same name and the same content, in
the sense of `paper`, for it and for each constant that it uses, directly or through others, in types, definitions and
proofs.  The skipped constants use only skipped ones.  So together they are a part of both environments, and the old
record says that they are type-correct: the kernel's judgement on a constant depends only on what it uses and on the
constants the kernel knows by name, and `since` refuses if one of these is not skipped.  The pieces of the new export
check the others: in a piece a skipped theorem stands as an axiom with the same type, as any theorem outside the piece
does, and the argument above for the pieces applies with the skipped constants as its first steps.  The old record has
to be complete, `report` being run on it, and of the same checker.  An axiom that is not permitted is refused here,
beside `compare`.  The skipped constants are the intervals in DIR/skipped.txt; the record has its hash, and each line of
a piece the hash of the list it was made with.  Without the list, or with another one, such lines do not count.  `report`
verifies that each constant is skipped or among the own constants of an accepted piece, and says how many of each.  OLD may
itself rest on an earlier record in this way.  Each interval of skipped.txt ends with a number: 0 if the constants were
checked in the record OLD, 1 if OLD has skipped them and they were checked in the one before it, and so on.  `since`
prints these records with their numbers of constants, and the verdict names them.

With `--renamed TABLE` the old export is read with other names, for a text whose declarations or modules were renamed.  A
line of TABLE has its fields separated by tabs, `#` begins a comment:

    OLD NEW                 the name OLD, and each name below it: OLD.x becomes NEW.x; the longest OLD counts
    module OLD NEW          the module's name in the names that carry one: `_private.OLD.0.x`, `x._@.OLD.1.y`; what follows
                            `_private.OLD.0` is renamed by the other lines
    suffix _OLD _NEW...     the end of a component, which Lean gives to an instance without a name from the first name of
                            its module; of the _NEW the one that gives a name of the new export.  With an empty first field: an ending that `inst…`
                            has not had, for Lean adds it only if the instance names nothing from its own first name

The old export can be on another machine.  There `table` runs `report` and, if the record is complete, writes
DIR/entries.json.gz: the hashes of the configuration, of the exports and of the checker, the earlier records, and for
each constant of the solution export, in order, its name, the hash of its entry and the number of the
earlier record that has checked it, 0 for this one.  The SHA-256 of the table goes to hashes.json and to a line `table`
of verdicts.tsv.  OLDDIR then needs hashes.json, verdicts.tsv and entries.json.gz, a few megabytes.  If the export is
missing, `since` reads the table.  It goes on only if its SHA-256 is the one in both files, if it is of the
configuration, the exports and the checker of the record, and if its names and hashes give the hash `content`.  They
are what `since` compares in any case, so the argument above does not change; trusted beyond it is that the machine with
the export ran `table` as it stands here.  `--renamed` needs the export itself.

Why this is sound.  Let r be the map of names.  `since` verifies on all constants of the old export that r is injective, which
excludes that a new name is that of one that stays; that it moves no universe parameter; that it neither moves nor hits a constant
that the kernel knows by name or a permitted axiom; and that the recursor I.rec, whose name the kernel makes from that
of I, becomes r(I).rec.  The kernel uses names for nothing else than to find a constant and to tell two apart.  So
the old export with r applied to it is type-correct as the old one is, constant by constant, and it takes the place of
the old export above: a constant is skipped if its name, universe parameters, type, value and all it uses are those of
an old one after r.  Nothing is trusted of TABLE: a wrong line leads to a refusal or to more constants to check.

What it does not cover; such a constant is checked again, with what uses it.  A private name whose module TABLE does not
have.  A name that Lean numbers or makes in another way after the move (`_proof_3`, `match_1`, an instance without a
name).  Another order of constructors, of the types of a mutual definition or of universe parameters, or other names of these:
they are compared as they stand.  Another reducibility hint: it changes no verdict, but is part of the entry.
A name inside a string or a quoted syntax, as in the default value of an argument.  Not compared, as before: the
names of bound variables, with those that Lean makes for instance arguments from the module's name, and the kind of
their brackets.  DIR/renaming.tsv is a copy of TABLE, and the record has its hash.

`recorded` is for `scripts/verify_all.sh --full --pieces`.  The record of comparator/Full/KEY.json is the folder
ROOT/KEY; or ROOT/joint is the record of the joint configuration ROOT/joint.json, with the line that `paper` wrote for
comparator/Full/KEY.json.  It counts if `report` finds it complete and if the modules are today compiled from what they
were compiled from at the export: Lake's hashes of all their sources must agree, so a record of another text does not
count, nor one that does not say what it was made from.  Each configuration has a line `CONFIG: accepted in pieces ...`
or `CONFIG: NOT RUN: ...` with the reason, and the exit status is 0 only if all are accepted.  With `--section` it
writes to FILE the section of results/VERIFICATION_RUN.md on the third tier: the same verdicts, with the numbers of
pieces and of constants, the times and the memory that the records give.

`export` and `check` go on only if Lake finds the modules of the statements and the solutions up to date, because the
exporter reads the compiled files; `check` also stops if they were compiled from something else than at the export.

What is recorded, in DIR/verdicts.tsv: the commit at the time of `export`, the hashes of CONFIG, of the two exports and
of the checker with the libraries of Lean, the interval, the hash of the piece's file, the outcome, the times, the
peak of memory and the closed definitions.  `report` reads the export again and accepts only lines with the present
hashes; `run` and `report` hash the bytes they read.  Trusted beyond a run of the comparator: this file, for the order,
the replacement and the cover.

Pieces can run at the same time: `run` with different numbers in one DIR, two at a time in 16 GB of memory with swap,
or on several machines, each with its own build of the text and its own export.  `gather` puts their records into DIR,
the only folder that still needs the export; of each OTHER it reads hashes.json, pieces.txt and verdicts.tsv.  It takes
a record only if it is of the same configuration, made from the same sources (Lake's hashes; other sources: below),
with the same checker and the same intervals, and if its solution export is the same: by the hash of the file, or by
the hash that `content` has written to the hashes.json of both folders.  The latter is taken of the names of all
constants, in their order, each with the hash of its entry that `paper` uses: equal hashes say that the two exports
differ at most in their numbering, in the names of bound variables and in the kind of brackets, so that a verdict on an
interval of one is a verdict on that of the other.  A line taken over in this way names the export it was made from.
If one record is refused, nothing is written.  The lines of `paper` are taken over too, and the definitions closed for
a piece stand in its line, so that closed.txt is not needed.

A record made from other sources gives its lines of pieces only, and only if the SHA-256 of its solution export is that of
DIR and each line has the hash of DIR/skipped.txt and the closed definitions that DIR/closed.txt gives the piece.  This
happens when the text differs in comments: Lake's hashes then differ and the exports need not.  The kernel sees nothing
but the export, so its verdict holds for DIR.  The line says at which commit and from which sources its export was made.
`compare`, `since` and `paper` are run on the sources of DIR, whose hashes the record keeps.

Then `gather` lists the pieces accepted twice, not accepted and missing; the exit status is 0 if every piece is
accepted.  Whether the record is complete, with the closed definitions and `compare`, is said by `report`.

Tried on [GL26b], third tier: AxiomMath's `relativelyPerfectComplexes_filteredColimit`, for which the kernel needs
more than 6 GB above the loaded library when it sees all proofs, takes 48 s and 1.9 GB as a piece of its own.

Tried on [LP26] in the first tier (30 statements, 9 740 constants): four pieces, accepted in 3 to 5 s each with
138 MB, like the one run; `compare` fails when a statement of the challenge is changed.
"""
import array
import contextlib
import ctypes
import glob
import gzip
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
# What the kernel knows by its name.
KNOWN = PRIMITIVE + QUOT + """Eq Eq.refl Bool Bool.true Bool.false Nat.zero Nat.succ List.nil List.cons Lean.reduceBool
Lean.reduceNat""".split()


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


def opened(path):
    """The bytes of an export, which may be packed: PATH.gz is read if PATH is missing."""
    return open(path, "rb") if os.path.exists(path) else io.BufferedReader(gzip.open(f"{path}.gz"))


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
        with opened(self.path) as f:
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


    def affected(self, changed, proofs=False):
        """The positions of the constants whose check may see one of `changed`: directly, or through the type of a
        theorem, or through the type or value of another constant.  With `proofs`: of all that use one of `changed`,
        directly or through others, proofs included.  One pass, since each uses only earlier ones."""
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
                if in_type or in_value and (proofs or kind != "thm"):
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


def write_piece(ex, conf, lo, hi, keep, target, closed=(), skip=frozenset()):
    """The export with the constants lo, ..., hi - 1, those at the positions `skip` excepted, whole and the definitions
    `closed` with their types only; how many constants it has, and how many theorems are assumed."""
    if missing := [n for n in keep if ex.position(n) is None]:
        sys.exit("keep.txt names constants that the export does not have: " + ", ".join(missing))
    whole, shut = set(range(lo, hi)) - skip | {ex.position(n) for n in keep}, closable(ex, conf, lo, hi, keep, closed)
    marks, seen = ex.reach(whole, base(ex, conf), shut)
    if unused := [n for n in closed if ex.position(n) not in seen]:
        sys.exit(f"closed.txt, piece {lo} {hi}: the piece does not use " + ", ".join(unused))
    position = assumed = 0
    digest = hashlib.sha256()
    with opened(ex.path) as f, open(target, "wb") as o:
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
    for m in () if by_table(d) else ("challenge", "solution"):     # `since` checks the hash of the table
        path = f"{d}/{m}.ndjson"
        if m == "challenge" and not os.path.exists(path) and any(
                r.split("\t")[1:7] == found[1:] + ["compare", "accepted"] for r in lines(f"{d}/verdicts.tsv")):
            continue
        if m == "solution" and not os.path.exists(path) and os.path.exists(f"{path}.gz"):
            continue                             # whoever reads it compares the hash of the unpacked bytes
        s = os.stat(path)
        if [s.st_size, s.st_mtime_ns] != k[m + "_file"]:
            sys.exit(f"{path} has changed since `export`")
    return found


def by_table(d):
    """Whether the folder `d` has the table of its solution export in place of the export."""
    return os.path.exists(f"{d}/entries.json.gz") and not any(
        os.path.exists(f"{d}/solution.ndjson{x}") for x in ("", ".gz"))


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


def written(parts):
    """A name as it is written, from its components."""
    return ".".join(map(str, parts))


class Renaming:
    """The map of names that a table gives, for the names of an old export; `new` has the names of the new one, as tuples
    of components (numbers are `int`)."""

    def __init__(self, path, new):
        self.path, self.names, self.modules, self.suffixes, self.new = path, {}, {}, [], new
        self.image = {}       # the names met -> their images
        self.constants = set()
        self.fixed = set()    # what has to stay: the universe parameters
        self.recursors = set()
        split = lambda x: tuple(int(y) if y.isdigit() else y.strip("«»") for y in re.findall(r"«[^»]*»|[^.]+", x))
        for line in lines(path):
            row = line.split("\t")
            if row[0] == "suffix" and len(row) > 2:
                self.suffixes.append((row[1], row[2:]))
                continue
            table = self.modules if row[0] == "module" and len(row) == 3 else self.names
            if len(row) != (3 if table is self.modules else 2) or not all(map(split, row[-2:])):
                sys.exit(f"{path}: not a line of a table: {line}")
            if table.setdefault(split(row[-2]), split(row[-1])) != split(row[-1]):
                sys.exit(f"{path}: two new names for {row[-2]}")

    def below(self, parts):
        """The image by the lines OLD NEW and `suffix`."""
        for n in range(len(parts), 0, -1):
            if parts[:n] in self.names:
                parts = self.names[parts[:n]] + parts[n:]
                break
        for i, x in enumerate(parts):
            for old, others in self.suffixes:
                if isinstance(x, str) and x.endswith(old) and (old or x.startswith("inst") and parts[:i + 1] not in self.new):
                    good = [y for y in (parts[:i] + (x[:len(x) - len(old)] + o,) for o in others) if y in self.new]
                    if len(good) == 1:
                        parts = good[0] + parts[i + 1:]
        return parts

    def __call__(self, parts):
        if parts in self.image:
            return self.image[parts]
        head, rest = (), parts
        if parts[:1] == ("_private",):
            end = next((i for i, x in enumerate(parts) if isinstance(x, int)), None)
            if end is None:
                rest = ()
                head = parts
            else:
                head, rest = parts[:1] + self.modules.get(parts[1:end], parts[1:end]) + parts[end:end + 1], parts[end + 1:]
        tail = ()
        if "_@" in rest:
            i = rest.index("_@")
            end = next((j for j in range(i + 1, len(rest)) if isinstance(rest[j], int)), len(rest))
            rest, tail = rest[:i], ("_@",) + self.modules.get(rest[i + 1:end], rest[i + 1:end]) + rest[end:]
        self.image[parts] = found = head + self.below(rest) + tail
        return found

    def verify(self, known):
        """Ends the program unless the map is injective on the constants and leaves alone what it has to; `known`: the
        constants that the kernel knows by name, and the permitted axioms.  How many constants it moves."""
        known = {tuple(n.split(".")) for n in known}
        moved = {a: self(a) for a in self.constants if self(a) != a}
        say = lambda why, a: sys.exit(f"{self.path}: {why}: {written(a)} becomes {written(self(a))}")
        for a in sorted(known, key=written):
            if self(a) != a:
                say("the kernel knows this constant by its name, or it is a permitted axiom", a)
        for a, b in moved.items():
            if b in known:
                say("the kernel knows the new name, or it is a permitted axiom", a)
        for a in self.fixed:
            if self(a) != a:
                say("a universe parameter", a)
        for a in self.recursors:
            if self(a) != self(a[:-1]) + a[-1:]:
                say("a recursor does not keep its place below its type", a)
        first = {}
        for a in self.constants:
            if first.setdefault(self(a), a) != a:
                sys.exit(f"{self.path} is not injective: {' and '.join(sorted(map(written, (first[self(a)], a))))} become "
                         + written(self(a)))
        return len(moved)


def entries(path, expected, renaming=None, seen=None):
    """The constants of an export, as name -> hashes of the entry without its numbering: of the whole, and for a
    theorem also of its universe parameters and type (else None).  With a `renaming`: after it.  The set `seen` gets all
    names, as tuples of components."""
    h16 = lambda b: hashlib.blake2b(b, digest_size=16).digest()
    names, levels, exprs, text, found = {0: h16(b"anonymous")}, {0: h16(b"zero")}, bytearray(), {0: ""}, {}
    parts, hashed = {0: ()}, {(): names[0]}     # for a renaming: the old names, and the hashes of the new ones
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

    def of_name(x):
        """The hash that a name with the components x has as a line of an export."""
        if x not in hashed:
            pre, last = of_name(x[:-1]).hex(), x[-1]
            d = {"num": {"i": last, "pre": pre}} if isinstance(last, int) else {"str": {"pre": pre, "str": last}}
            hashed[x] = h16(json.dumps(d, sort_keys=True).encode())
        return hashed[x]

    with opened(path) as f:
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
            if number and number[1] == "in" and (renaming or seen is not None):
                x = d.get("str") or d["num"]
                n = parts[number[0]] = parts[x["pre"]] + (x["str"] if "str" in x else x["i"],)
                if seen is not None:
                    seen.add(n)
                if renaming:
                    names[number[0]], text[number[0]] = of_name(renaming(n)), written(renaming(n))
                    continue
            value = h16(json.dumps(plain(d, ""), sort_keys=True).encode())
            if number is None:
                (kind, c), = d.items()
                if renaming:
                    renaming.constants.update(parts[x["name"]] for x in (c["types"] + c["ctors"] + c["recs"] if "types" in c
                                                                         else [c]))
                    renaming.fixed.update(parts[u] for x in c.get("types", [c]) + c.get("recs", []) for u in x["levelParams"])
                    renaming.recursors.update(parts[x["name"]] for x in c.get("recs", []))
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


def skipped(d, k):
    """The list of the constants that an earlier record has checked: its hash and the positions.  ("", the empty set) if
    `since` has not run for the present exports.  Ends the program if skipped.txt is not the file that `since` wrote."""
    path = f"{d}/skipped.txt"
    rows = [r for r in (l.split("\t") for l in lines(f"{d}/verdicts.tsv")) if r[1:5] == k[1:5] and r[5].startswith("since ")]
    if not rows or not os.path.exists(path):
        if rows or os.path.exists(path):
            sys.exit(f"{path} and the line `since` of verdicts.tsv do not belong together: one of them is missing")
        return "", frozenset()
    if rows[-1][6] != "accepted" or rows[-1][7] != sha(path)[:16]:
        sys.exit(f"{path} is not the file that `since` wrote")
    return rows[-1][7], frozenset(p for l in lines(path) for p in range(*map(int, l.split()[:2])))


def earlier(d, k):
    """The earlier records on which the one in `d` rests, the last one first: what each is, and how many of the skipped
    constants were checked there."""
    rows = [r for r in (l.split("\t") for l in lines(f"{d}/verdicts.tsv")) if r[1:5] == k[1:5] and r[5].startswith("since ")]
    return json.loads(next(x for x in rows[-1] if x.startswith("records: "))[9:]) if rows else []


def rests_on(d, k):
    """The same for a verdict; empty if every constant is checked in the pieces of `d`."""
    found = earlier(d, k)
    return found and (f"{sum(n for _, n in found)} constants not checked again, but accepted with all they use in "
                      f"{len(found)} earlier record(s): " + ", ".join(f"{n} in {what}" for what, n in found)) or ""


def origins(d, k, ex):
    """For each constant that the record in `d` has skipped, by name: the number of the earlier record."""
    if not skipped(d, k)[1]:
        return {}
    rows = [tuple(map(int, l.split())) for l in lines(f"{d}/skipped.txt")]
    return {ex.names[n]: i for lo, hi, i in rows for p in range(lo, hi) for n in ex.decls[p][1]}


def intervals(numbers):
    """Pairs (position, number), in order, as intervals [lo, hi, number]."""
    found = []
    for p, i in numbers:
        if found and found[-1][1:] == [p, i]:
            found[-1][1] = p + 1
        else:
            found.append([p, p + 1, i])
    return found


def table(conf, d, confs):
    """Writes what `since` needs of the solution export of a complete record, and the hash of this table to the record."""
    if report(conf, d, confs):
        sys.exit(f"the record of {conf} is not complete")
    k, found = key(conf, d), content(conf, d)
    ex = load(d, k)
    older = origins(d, k, ex)
    text = json.dumps({"record": k[1:], "earlier": earlier(d, k), "constants": [
        [n, h, older.get(n, -1) + 1] for n, h in found]}).encode()
    with open(f"{d}/entries.json.gz", "wb") as h, gzip.GzipFile("", "wb", mtime=0, fileobj=h) as z:
        z.write(text)
    made = hashes_of(d)
    made["table"] = hashlib.sha256(text).hexdigest()
    with open(f"{d}/hashes.json", "w", encoding="utf-8") as h:
        json.dump(made, h, indent=1)
    record(d, k + ["table", "accepted", made["table"], f"{len(ex.decls)} constants, all checked",
                   time.strftime("%FT%TZ", time.gmtime())])
    return 0


def tabled(d, k):
    """The table in `d`, whose bytes must have the hash that the record of the same exports has."""
    with gzip.open(f"{d}/entries.json.gz") as h:
        text = h.read()
    made, digest = hashes_of(d), hashlib.sha256(text).hexdigest()
    if digest != made.get("table"):
        sys.exit(f"{d}/entries.json.gz has not the hash `table` of hashes.json")
    if not any(r.split("\t")[1:8] == k[1:] + ["table", "accepted", digest] for r in lines(f"{d}/verdicts.tsv")):
        sys.exit(f"{d}/verdicts.tsv has no line of `table` for this table: its record is not known to be complete")
    found = json.loads(text)
    if found["record"] != k[1:]:
        sys.exit(f"{d}/entries.json.gz is of another record")
    if hashlib.sha256(json.dumps([c[:2] for c in found["constants"]]).encode()).hexdigest() != made.get("content"):
        sys.exit(f"{d}/entries.json.gz is of another export: it does not give the hash `content` of hashes.json")
    return found


def since(conf, d, old, olddir, confs, table=None):
    k, before = key(conf, d), key(old, olddir)
    if before[4] != k[4]:
        sys.exit(f"the record of {old} is of another checker")
    if not any(x.split("\t")[1:7] == k[1:] + ["compare", "accepted"] for x in lines(f"{d}/verdicts.tsv")):
        sys.exit(f"`compare` has not accepted {conf}")
    given = tabled(olddir, before) if by_table(olddir) else None
    if given and table:
        sys.exit("--renamed needs the old export itself")
    if not given and report(old, olddir, confs):
        sys.exit(f"the record of {old} is not complete")
    seen = set() if table else None
    mine = {n: h.hex() for n, (h, _) in entries(f"{d}/solution.ndjson", k[3], seen=seen).items()}
    renaming, note = table and Renaming(table, seen), ""
    theirs = {c[0]: c[1] for c in given["constants"]} if given else {
        n: h.hex() for n, (h, _) in entries(f"{olddir}/solution.ndjson", before[3], renaming).items()}
    if given:
        note = f", read from its table {hashes_of(olddir)['table'][:16]}"
    if table:
        moved = renaming.verify(KNOWN + config(conf)["permitted_axioms"] + config(old)["permitted_axioms"])
        if os.path.abspath(table) != os.path.abspath(f"{d}/renaming.tsv"):
            shutil.copyfile(table, f"{d}/renaming.tsv")
        note = f", names changed by renaming.tsv {sha(table)[:16]}"
        print(f"{moved} of {len(renaming.constants)} constants of the old export are moved, injectively")
    other = {n for n, h in mine.items() if n not in theirs or theirs[n] != h}
    absent = other - theirs.keys()
    missing = len(absent)
    for n in sorted(other)[:50]:
        print(f"  {'not there' if n in absent else 'another entry'}: {n}")
    del mine, theirs
    ex = load(d, k)
    allowed = set(config(conf)["permitted_axioms"])
    if axioms := [ex.names[n] for kind, own, *_ in ex.decls if kind == "axiom" for n in own if ex.names[n] not in allowed]:
        sys.exit("axioms that are not permitted: " + " ".join(axioms[:5]))
    rest = ex.affected({ex.position(n) for n in other}, proofs=True) if other else set()
    if basic := [n for n in KNOWN if n in other or ex.position(n) in rest]:
        sys.exit("differ, and the kernel uses them without naming them: " + " ".join(sorted(basic)))
    chain = [f"{os.path.basename(old)} (solution export {before[3]}, commit {before[0]}{note})"] + [
        what for what, _ in (given["earlier"] if given else earlier(olddir, before))]
    if given:
        older = {n: i - 1 for n, _, i in given["constants"] if i}
    else:
        older = origins(olddir, before, load(olddir, before)) if len(chain) > 1 else {}
    if table:
        older = {written(b): older[written(a)] for a, b in renaming.image.items() if written(a) in older}
    count, skip = len(ex.decls), [(p, older.get(ex.names[ex.decls[p][1][0]], -1) + 1) for p in range(len(ex.decls))
                                  if p not in rest]
    with open(f"{d}/skipped.txt", "w", encoding="utf-8") as h:
        h.write(f"# {conf}, solution export {k[3]}: checked in the record of {old}, solution export {before[3]}\n")
        h.writelines(f"{lo} {hi} {i}\n" for lo, hi, i in intervals(skip))
    record(d, k + [f"since {before[1]}", "accepted", sha(f"{d}/skipped.txt")[:16], f"{len(skip)} of {count} constants skipped",
                   "records: " + json.dumps([[what, sum(i == j for _, i in skip)] for j, what in enumerate(chain)]), f"{count - len(skip)} to check: {missing} names not there, {len(other) - missing} "
                   "with another entry, and what uses them", time.strftime("%FT%TZ", time.gmtime())])
    print(rests_on(d, k))
    return 0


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
    """The accepted pieces of the present exports: (lo, hi, closed definitions).  Those that have left out constants
    count only with the list they were made with."""
    found, mark = [], skipped(d, k)[0]
    for r in (r.split("\t") for r in lines(f"{d}/verdicts.tsv")):
        if (r[1:5] == k[1:5] and r[6] == "accepted" and r[5][0].isdigit()
                and all(x == f"skipped: {mark}" for x in r[7:] if x.startswith("skipped: "))):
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
    ex, closed, (mark, skip) = load(d, k), closed_in(d, lo, hi), skipped(d, k)
    if pieces(d)[-1][1] != len(ex.decls):
        sys.exit("pieces.txt is of another export: run `plan` again")
    closable(ex, conf, lo, hi, lines(f"{d}/keep.txt"), closed)
    if rest := open_elsewhere(ex, closed, verdicts(d, k)):
        print(lo, hi, "not run; first run the pieces of the definitions closed in it:", ", ".join(rest), flush=True)
        return False
    part = os.path.abspath(f"{d}/piece-{lo}-{hi}.ndjson")
    count, assumed = write_piece(ex, conf, lo, hi, lines(f"{d}/keep.txt"), part, closed, skip)
    own = len(set(range(lo, hi)) - skip)
    del ex
    begin, size = time.time(), os.path.getsize(part) >> 20
    outcome, digest, seconds, peak = check(part, f"{d}/piece-{lo}-{hi}.log")
    record(d, k + [f"{lo} {hi}", outcome, digest, f"{own} own constants, {count} in the file ({size} MB), "
                   f"{assumed} theorems assumed", f"{begin - start:.0f} s to write", f"{seconds:.0f} s kernel",
                   f"{peak} MB"] + ["closed: " + json.dumps(closed, ensure_ascii=False)] * bool(closed)
           + [f"skipped: {mark}"] * bool(mark) + [time.strftime("%FT%TZ", time.gmtime())])
    return outcome == "accepted"


def known_closed(ex, conf, skip, path=None):
    """For each theorem of the list `path` (scripts/comparator-closed.tsv) that is in the export and not in `skip`: its
    position and those of the listed definitions that can be closed for it and that it uses."""
    path, found = path or os.path.join(os.path.dirname(os.path.abspath(__file__)), "comparator-closed.tsv"), {}
    for theorem, names in (l.split("\t") for l in lines(path)):
        p = ex.position(theorem)
        if p is None or p in skip:
            continue
        at = {n: q for n in names.split() if (q := ex.position(n)) is not None and q < p and ex.decls[q][0] == "def"
              and q not in base(ex, conf)}
        seen = ex.reach({p}, base(ex, conf), set(at.values()))[1]
        if used := [n for n, q in at.items() if q in seen]:
            found[p] = used
    return found


def set_apart(parts, single, skip):
    """The intervals `parts` with each position of `single` in an interval of its own.  Neighbours that are all in `skip`
    stay with it if they come after it, and go to the interval before it, if there is one, if they come before it."""
    found = []
    for lo, hi in parts:
        for p in sorted(p for p in single if lo <= p < hi):
            if found and all(q in skip for q in range(lo, p)):
                found[-1] = (found[-1][0], p)
            elif lo < p:
                found.append((lo, p))
            lo = p
            end = next((q for q in range(p + 1, hi) if q not in skip), hi)
            found.append((p, end))
            lo = end
        if lo < hi:
            found.append((lo, hi))
    return found


def plan(conf, d, n, cost):
    k = key(conf, d)
    ex = load(d, k)
    skip = skipped(d, k)[1]
    w = [0 if p in skip else x for p, x in enumerate(weights(ex, cost))]
    n = min(n, len(w) - len(skip))      # of no weight: the constants that are not checked here
    known = known_closed(ex, conf, skip)
    parts = set_apart(cut(w, n) if n else [(0, len(w))], known, skip)
    with open(f"{d}/closed.txt", "w", encoding="utf-8") as h:
        h.writelines(f"{lo} {hi} {name}\n" for lo, hi in parts for name in known.get(lo, []))
    with open(f"{d}/pieces.txt", "w", encoding="utf-8") as h:
        h.write(f"# {conf}, solution export {k[3]}: {len(ex.decls)} constants\n")
        h.writelines(f"{lo} {hi}\n" for lo, hi in parts)
    for lo, hi in parts:
        print(lo, hi, f"{100 * sum(w[lo:hi]) / max(1, sum(w)):.1f} %", ex.names[ex.decls[hi - 1][1][0]],
              *(["closed:", *known[lo]] if lo in known else []), flush=True)


def run(conf, d, chosen):
    k, bad = key(conf, d), 0
    for i, (lo, hi) in enumerate(pieces(d), 1):
        if chosen and str(i) not in chosen:
            continue
        if (lo, hi) in {x[:2] for x in verdicts(d, k)}:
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


def own_modules(rows, conf):
    """What the last line of `paper` for `conf` among `rows` says of its export, if it accepts; else None."""
    last = [r for r in rows if r[5] == f"paper {sha(conf)[:16]}"][-1:]
    return last[0][8] if last and last[0][6] == "accepted" else None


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
    if okay and (skip := skipped(d, k)[1]):
        here = set().union(*(range(lo, hi) for lo, hi, _ in valid)) - skip
        assert here | skip == set(range(n)) and not here & skip
        print(f"{rests_on(d, k)}; {len(here)} checked here; together {n}")
        print("every constant is checked, here or in the earlier record, all accepted")
    else:
        print("every constant is checked, all accepted" if okay else "not complete")
    for c in confs:
        alone = own_modules(rows, c)
        print(f"{c}, {len(config(c)['theorem_names'])} statements:",
              f"accepted, with its own modules ({alone})" if okay and alone else
              "no verdict: its own modules are accepted, the joint record is not complete" if alone else
              "covered by the joint verdict only" if okay else "no verdict")
    return 0 if okay else 1


def why_not(conf, d, confs, built):
    """Why the record in `d` is not a complete one of `conf` for the present text; empty if it is.  `built` gives the
    hashes of what the modules of a configuration are compiled from."""
    try:
        with open(f"{d}/hashes.json", encoding="utf-8") as h:
            made = json.load(h)
        if "compiled" not in made:
            return "the record does not say what its modules were compiled from"
        if made["compiled"] != built(conf):
            return f"the record is of another text, commit {made.get('commit', 'unknown')}"
        if not report(conf, d, confs):
            return ""
        bad = [r for r in (r.split("\t") for r in lines(f"{d}/verdicts.tsv")) if r[6] in ("failed", "rejected")]
        return "the record is not complete" + (f"; {len(bad)} line(s) of it are not acceptances" if bad else "")
    except FileNotFoundError as e:
        return f"no record: {e.filename} is missing"
    except SystemExit as e:
        return str(e.code).strip().split("\n")[-1]


def figures(d, k):
    """What the record in `d` says of its accepted pieces, each interval once, as cells of a table: their number, the
    constants, the time in the kernel, the largest peak of memory, the export.  Then the closed definitions, and the
    attempts that were not acceptances."""
    rows = [r for r in (r.split("\t") for r in lines(f"{d}/verdicts.tsv")) if r[1:5] == k[1:5] and r[5][0].isdigit()]
    good = {}
    for r in rows:
        if r[6] == "accepted":
            good.setdefault(r[5], r)
    number = lambda r, unit: next((int(x[:-len(unit)]) for x in r[7:] if re.fullmatch(r"\d+" + unit, x)), 0)
    seconds = sum(number(r, " s kernel") for r in good.values())
    n = max((int(i.split()[1]) for i in good), default=0)
    return ([str(len(good)), f"{n:,}".replace(",", " "), f"{seconds / 3600:.1f} h" if seconds >= 3600 else f"{seconds} s",
             f"{max((number(r, ' MB') for r in good.values()), default=0) / 1024:.1f} GB", f"`{k[3]}`"],
            sorted({n for r in good.values() for x in r[7:] if x.startswith("closed: ") for n in json.loads(x[8:])}),
            [f"constants {r[5].split()[0]} to {int(r[5].split()[1]) - 1}: {r[6]}" for r in rows if r[6] != "accepted"])


def section(root, confs, said, reasons, joint_of):
    """The section of results/VERIFICATION_RUN.md on the third tier; `joint_of`: the configurations of the joint record,
    if it counts for one of them."""
    name = lambda c: f"[{os.path.basename(c)[:-len('.json')]}]"
    size = lambda c: str(len(config(c)["theorem_names"]))
    records = [(", ".join(map(name, joint_of)) + ", jointly", f"{root}/joint.json", f"{root}/joint")] if joint_of else []
    records += [(name(c), c, f"{root}/{name(c)[1:-1]}") for c in confs
                if c in said and "jointly" not in said[c]]
    text = ["## Third tier of the comparator", "",
            "Written by `scripts/comparator_pieces.py recorded` from the records of the checks in pieces: this run has built",
            "the statements and the solutions of the third tier, and has read the verdicts.  What a verdict in pieces says is in",
            "[`VERIFICATION.md`](VERIFICATION.md), \"Comparator\".", "", "| preprint | statements | verdict |", "|---|---|---|"]
    text += [f"| {name(c)} | {size(c)} | " + (said[c] if c in said else "NOT RUN: " + "; ".join(reasons[c])) + " |"
             for c in confs]
    notes = []
    if records:
        text += ["", "| record | statements | pieces | constants | kernel | most memory | export of the solution |",
                 "|---|---|---|---|---|---|---|"]
        for what, c, d in records:
            cells, closed, others = figures(d, key(c, d))
            text.append("| " + " | ".join([what, size(c)] + cells) + " |")
            notes += [f"* {what}: checked with a definition closed, which another piece accepts with its body: "
                      + ", ".join(f"`{x}`" for x in closed)] * bool(closed)
            notes += [f"* {what}: not an acceptance, and covered by accepted pieces: {x}" for x in others]
        text += ["", "* constants: the entries of the export of the solution, that is, everything on which the statements and their",
                 "  proofs rest; an inductive type with its constructors and recursors is one entry;",
                 "* kernel: the time of `leanchecker` by the clock, summed over the accepted pieces;",
                 "* most memory: the largest peak of one piece with its swap, in units of 2^30 bytes;",
                 "* export: the first 16 digits of the SHA-256 hash of the solution's export, from which the pieces were cut."]
    if joint_of:
        k = key(f"{root}/joint.json", f"{root}/joint")
        rows = [r for r in (r.split("\t") for r in lines(f"{root}/joint/verdicts.tsv")) if r[1:5] == k[1:5]]
        text += ["", "Each preprint of the joint record was then compared, with its own modules alone, with the joint export; what",
                 "differs or is missing there was checked again from its own export:", "",
                 "| preprint | compared | checked again |", "|---|---|---|"]
        for c in (c for c in joint_of if "jointly" in said.get(c, "")):
            r = [r for r in rows if r[5] == f"paper {sha(c)[:16]}"][-1]
            again = next((x for x in r[10:] if "constants checked from its own export" in x), "nothing")
            text.append(f"| {name(c)} | {r[9]} | {again} |")
    return "\n".join(text + [""] * bool(notes) + notes) + "\n"


def recorded(root, confs, built=compiled, target=None):
    """One line for each configuration: whether `root` has a complete record of it for the present text.  The section
    of results/VERIFICATION_RUN.md about it is written to `target`."""
    joint_of = []
    said, reasons, both = {}, {c: [] for c in confs}, f"{root}/joint.json"
    if os.path.exists(both):
        of = {config(c)["challenge_module"]: c for c in confs}
        parts = [of.get(m) for m in config(both)["challenge_module"].split()]
        wrong = "it has a module of no configuration given" if None in parts else why_not(both, f"{root}/joint", parts, built)
        rows = [] if wrong else [r.split("\t") for r in lines(f"{root}/joint/verdicts.tsv")]
        k = [] if wrong else key(both, f"{root}/joint")
        for c in confs if wrong else parts:
            alone = "" if wrong else own_modules([r for r in rows if r[1:5] == k[1:5]], c) or ""
            if alone.endswith("of the same build"):
                said[c] = f"accepted in pieces, jointly with others and with its own modules, {len(pieces(root + '/joint'))} pieces" + (
                    f"; {x}" if (x := rests_on(f"{root}/joint", k)) else "")
                joint_of = parts
            else:
                reasons[c].append("joint record: " + (wrong or "`paper` has not accepted it for this build"))
    for c in confs:
        if c in said:
            continue
        d = f"{root}/{os.path.basename(c)[:-len('.json')]}"
        if wrong := why_not(c, d, [], built):
            if not reasons[c] or os.path.exists(f"{d}/pieces.txt"):     # else the folder has only served `paper`
                reasons[c].append(wrong)
        else:
            said[c] = f"accepted in pieces, {len(pieces(d))} pieces" + (f"; {x}" if (x := rests_on(d, key(c, d))) else "")
    for c in confs:
        print(f"{c}: " + (said[c] if c in said else "NOT RUN: " + "; ".join(reasons[c])))
    if target:
        with open(target, "w", encoding="utf-8") as h:
            h.write(section(root, confs, said, reasons, joint_of))
    return 0 if len(said) == len(confs) else 1


def hashes_of(d):
    with open(f"{d}/hashes.json", encoding="utf-8") as h:
        return json.load(h)


def content(conf, d):
    """Writes to hashes.json the hash of the constants of the solution export, in order, each with its name and the hash
    of its entry without the numbering.  Returns these pairs."""
    k, made = key(conf, d), hashes_of(d)
    found = [[n, h[0].hex()] for n, h in entries(f"{d}/solution.ndjson", k[3]).items()]
    made["content"] = hashlib.sha256(json.dumps(found).encode()).hexdigest()
    with open(f"{d}/hashes.json", "w", encoding="utf-8") as h:
        json.dump(made, h, indent=1)
    print("content", made["content"], len(found), "names")
    return found


def other_sources(d, other):
    """Whether the exports in `other` were made from other sources than those in `d`, by Lake's hashes."""
    return hashes_of(other).get("compiled") != hashes_of(d).get("compiled")


def refused(d, other, k):
    """Why the record in `other` is not one of the export in `d`, whose key is `k`; empty if it is."""
    mine, theirs = hashes_of(d), hashes_of(other)
    rows = [r.split("\t") for r in lines(f"{other}/verdicts.tsv")]
    if theirs["config"] != mine["config"]:
        return "it is of another configuration"
    if "compiled" not in mine or "compiled" not in theirs:
        return "it is not known what it was made from"
    if other_sources(d, other) and theirs["solution"] != mine["solution"]:
        return "it is made from other sources, and its solution export is another file"
    if theirs["solution"] != mine["solution"]:
        if "content" not in mine or "content" not in theirs:
            return "its solution export is another file; run `content` in both folders"
        if theirs["content"] != mine["content"]:
            return "its solution export says something else"
    if pieces(other) != pieces(d):
        return "its pieces are other intervals"
    lists = [sha(p) if os.path.exists(p) else "" for p in (f"{d}/skipped.txt", f"{other}/skipped.txt")]
    if lists[0] != lists[1]:
        return "it has skipped other constants"
    if any(r[4] != k[4] for r in rows):
        return "a line is of another checker"
    if any(r[1] != k[1] or r[3] != theirs["solution"][:16] for r in rows):
        return "a line is of another export than its hashes.json"
    if wrong := [r[5] for r in rows if r[5][0].isdigit() and tuple(map(int, r[5].split())) not in pieces(d)]:
        return f"a line is of an interval that is no piece: {wrong[0]}"
    for r in rows if other_sources(d, other) else []:
        if r[5][0].isdigit():
            if [x[9:] for x in r[7:] if x.startswith("skipped: ")] != [lists[0][:16]] * bool(lists[0]):
                return f"it is made from other sources, and a line has skipped other constants: {r[5]}"
            names = sum((json.loads(x[8:]) for x in r[7:] if x.startswith("closed: ")), [])
            if set(names) != set(closed_in(d, *map(int, r[5].split()))):
                return f"it is made from other sources, and a line has other closed definitions: {r[5]}"
    return ""


def gather(conf, d, others):
    """The records of the folders `others` put into the one of `d`, and the state of each piece."""
    k, bad = key(conf, d), False
    for other in others:
        if why := refused(d, other, k):
            print(f"{other}: refused: {why}")
            bad = True
    if bad:
        sys.exit("nothing was written")
    where = {}
    for source in [d] + others:
        old, new, foreign = set(lines(f"{d}/verdicts.tsv")), [], other_sources(d, source)
        for r in (l.split("\t") for l in lines(f"{source}/verdicts.tsv")):
            if foreign:
                if not r[5][0].isdigit():
                    continue                     # `compare`, `since` and `paper` have to be run on the sources of `d`
                made = ", ".join(f"{m} {h}" for m, h in hashes_of(source)["compiled"].items())
                r = k[:5] + r[5:-1] + [f"from the same export, made at commit {r[0]} from other sources: {made}"] + r[-1:]
            elif source != d and r[1:5] != k[1:5]:
                if r[5] == "compare":
                    continue                     # it is about the challenge export as well
                r = r[:1] + k[1:5] + r[5:-1] + [f"from the exports {r[2]} {r[3]} of the same content"] + r[-1:]
            line = "\t".join(r)
            if r[1:5] == k[1:5] and r[5][0].isdigit() and (source == d or line not in old):
                where.setdefault(r[5], []).append((source, r[6]))
            if source != d and line not in old:
                new.append(line)
        with open(f"{d}/verdicts.tsv", "a", encoding="utf-8") as h:
            h.writelines(l + "\n" for l in new)
        if source != d:
            print(f"{source}: {len(new)} line(s) taken over")
    count = 0
    for i, (lo, hi) in enumerate(pieces(d), 1):
        found = where.get(f"{lo} {hi}", [])
        good = [s for s, outcome in found if outcome == "accepted"]
        count += bool(good)
        if len(good) > 1:
            print(f"piece {i}, constants {lo} to {hi - 1}: accepted {len(good)} times: {', '.join(good)}")
        elif not good:
            print(f"piece {i}, constants {lo} to {hi - 1}: " + ("not accepted: " + ", ".join(
                f"{outcome} ({s})" for s, outcome in found) if found else "missing"))
    print(f"{count} of {len(pieces(d))} pieces accepted")
    return 0 if count == len(pieces(d)) else 1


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
        own = "no verdict: its own modules are accepted, the joint record is not complete"
        n = len(Export(f"{t}/both/solution.ndjson").decls)
        with open(f"{t}/both/pieces.txt", "w", encoding="utf-8") as h:
            h.write(f"0 {n - 1}\n{n - 1} {n}\n")

        def says():
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                report(f"{t}/both.json", f"{t}/both", confs)
            return out.getvalue().split("\n")[-3:-1]

        assert says()[0].endswith(own) and says()[1].endswith("no verdict")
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
        # `recorded` with a joint record: accepted for the configuration that `paper` has accepted, and for no other
        shutil.copytree(f"{t}/both", f"{t}/records/joint", copy_function=shutil.copy2)
        shutil.copy2(f"{t}/both.json", f"{t}/records/joint.json")
        for now, good in (("2", True), ("1", False)):
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                assert recorded(f"{t}/records", confs, lambda _: {"M": now, "N": "3"}, f"{t}/section")
            with open(f"{t}/section", encoding="utf-8") as h:
                text = h.read()
            assert ("| [one], [other], jointly | 2 | 2 | " in text) == ("not in the joint export" in text) == good
            assert "| [other] | 1 | NOT RUN: joint record: " in text and text.count("| [one] | ") == 1 + good
            first, second = out.getvalue().split("\n")[-3:-1]
            assert first.startswith(f"{confs[0]}: " + ("accepted in pieces, jointly" if good else "NOT RUN: joint record: "))
            assert second.startswith(f"{confs[1]}: NOT RUN: joint record: ") and "no record" not in second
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

        # the list of known theorems: an unknown one, one that is skipped, names that cannot be closed or are not used
        ex = begin([])
        with open(f"{t}/list", "w", encoding="utf-8") as h:
            h.write("# a line\nC.no\tC.two\nC.same\tC.two C.lem Nat.add C.no\nC.all\tC.two\nC.two\tC.two\n")
        same, last = ex.position("C.same"), ex.position("C.all")
        assert known_closed(ex, conf, frozenset(), f"{t}/list") == {same: ["C.two"], last: ["C.two"]}
        assert known_closed(ex, conf, {last}, f"{t}/list") == {same: ["C.two"]}
        assert set_apart([(0, 5), (5, 9)], {2, 3, 8}, set()) == [(0, 2), (2, 3), (3, 4), (4, 5), (5, 8), (8, 9)]
        assert set_apart([(0, 5), (5, 9)], {6}, {5, 7, 8}) == [(0, 6), (6, 9)]
        assert set_apart([(0, 5)], {2}, {0, 1, 3}) == [(0, 2), (2, 4), (4, 5)]
        assert set_apart([(0, 5)], {}, {0}) == [(0, 5)]
        # accepted without the body, but only after the definition is accepted; the report names it
        ex = begin([("C.same", "C.two")])
        assert refused(ex, "C.same")
        assert not run(conf, d, [])
        bad, text = says()
        assert not bad and "closed, and accepted with a body elsewhere: C.two" in text
        assert figures(d, key(conf, d))[1:] == (["C.two"], [])
        # the same verdict without the one on the definition is not counted
        with open(f"{d}/verdicts.tsv", encoding="utf-8") as h:
            rows = h.read().splitlines(True)
        two = ex.position("C.two")
        with open(f"{d}/verdicts.tsv", "w", encoding="utf-8") as h:
            h.writelines(r for r in rows if r.split("\t")[5] != f"{two} {two + 1}")
        bad, text = says()
        assert bad and "not counted, closed there and not accepted with a body: C.two" in text
        # `recorded`: no record, one without its origin, of another text, incomplete, complete
        def verdict(root, now, conf=conf):
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                bad = recorded(root, [conf], lambda _: {"T": now}, f"{t}/section")
            return bad, out.getvalue().split("\n")[-2]

        def origin(**new):
            with open(f"{d}/hashes.json", encoding="utf-8") as h:
                old = json.load(h)
            with open(f"{d}/hashes.json", "w", encoding="utf-8") as h:
                json.dump(dict(old, **new), h)

        ex = begin([])
        assert not run(conf, d, [])
        shutil.copytree(d, f"{t}/records/c", copy_function=shutil.copy2)
        d, whole = f"{t}/records/c", d
        assert verdict(f"{t}/none", "1") == (1, f"{conf}: NOT RUN: no record: {t}/none/c/hashes.json is missing")
        assert "NOT RUN: the record does not say" in verdict(f"{t}/records", "1")[1]
        origin(compiled={"T": "1"}, commit="abc")
        assert verdict(f"{t}/records", "1") == (0, f"{conf}: accepted in pieces, {len(pieces(d))} pieces")
        with open(f"{t}/section", encoding="utf-8") as h:
            text = h.read()
        assert f"| [c] | 1 | {len(pieces(d))} | {pieces(d)[-1][1]} | " in text and "definition closed" not in text
        assert verdict(f"{t}/records", "2") == (1, f"{conf}: NOT RUN: the record is of another text, commit abc")
        with open(f"{d}/verdicts.tsv", encoding="utf-8") as h:
            rows = h.read().splitlines(True)
        for less in (rows[1:], rows[:-1]):                   # without the comparison; without the last piece
            with open(f"{d}/verdicts.tsv", "w", encoding="utf-8") as h:
                h.writelines(less)
            assert verdict(f"{t}/records", "1") == (1, f"{conf}: NOT RUN: the record is not complete")
        d = whole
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


def self_test_since():
    """A new text against the complete record of an old one: what is skipped is what agrees with all it uses, counted here
    from above; a changed value, type, proof or inductive type far below is checked again and found if it is wrong; an
    added axiom is refused; skipped and checked together are everything."""
    prefix = os.path.dirname(os.path.dirname(checker()))
    first = ("def S.c : Nat := 2\ndef S.d : Nat := Nat.pred S.c\ntheorem S.t : S.d = 1 := rfl\n"
             "theorem S.use (h : S.d = 1) : 1 = S.d := h.symm\ninductive S.I : Nat → Prop | mk : S.I 1\n"
             "theorem S.w : S.I 1 := S.I.mk\ntheorem S.far (p : Prop) (a : p) (_ : 1 = S.d) (_ : S.I 1) : p := a\n"
             "def S.free (n : Nat) : Nat := n\ntheorem S.alone : S.free 3 = 3 := rfl\n"
             "theorem S.s (p : Prop) (a : p) : p ∧ S.free 3 = 3 := ⟨S.far p a (S.use S.t) S.w, S.alone⟩\n")
    with tempfile.TemporaryDirectory() as t:
        env = dict(os.environ, LEAN_PATH=t, PATH=f"{prefix}/bin:{os.environ['PATH']}")

        def seal(name):
            hashes = {"config": sha(f"{t}/{name}.json"), "commit": name}
            for m in ("challenge", "solution"):
                st = os.stat(f"{t}/{name}/{m}.ndjson")
                hashes[m], hashes[m + "_file"] = sha(f"{t}/{name}/{m}.ndjson"), [st.st_size, st.st_mtime_ns]
            with open(f"{t}/{name}/hashes.json", "w", encoding="utf-8") as h:
                json.dump(hashes, h)
            record(f"{t}/{name}", key(f"{t}/{name}.json", f"{t}/{name}") + ["compare", "accepted"])

        def folder(name, lean, edit=None, goal="S.s"):
            """The exports of `lean`; `edit` changes the entry of the constant that it names."""
            os.makedirs(f"{t}/{name}")
            with open(f"{t}/{name}.lean", "w", encoding="utf-8") as h:
                h.write(lean)
            subprocess.run([f"{prefix}/bin/lean", "-o", f"{name}.olean", f"{name}.lean"], check=True, cwd=t, env=env)
            with open(f"{t}/{name}.json", "w", encoding="utf-8") as h:
                json.dump({"challenge_module": name, "solution_module": name, "theorem_names": [goal],
                           "permitted_axioms": ["propext"]}, h)
            path = f"{t}/{name}/solution.ndjson"
            for m in ("challenge", "solution"):
                with open(f"{t}/{name}/{m}.ndjson", "wb") as o:
                    subprocess.run([f"{prefix}/bin/leanexport", name, "--", goal, "propext"], stdout=o, check=True, env=env)
            if edit:
                ex, (target, change) = Export(path), edit
                with open(path, encoding="utf-8") as h:
                    text = h.read().splitlines()
                entry = {ex.names[n]: d for d in ex.decls for n in d[1]}
                for i, l in enumerate(text):
                    d = json.loads(l)
                    c = next(iter(d.values()))
                    if d.keys() & {"def", "thm"} and ex.names[c["name"]] == target:
                        change(c, entry)
                        text[i] = json.dumps(d, separators=(",", ":"))
                with open(path, "w", encoding="utf-8") as h:
                    h.write("\n".join(text) + "\n")
            seal(name)

        def said(f, *a):
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                bad = f(*a)
            return bad, out.getvalue()

        def refused(name, old="old", table=None):
            if table:
                with open(f"{t}/table.tsv", "w", encoding="utf-8") as h:
                    h.write(table)
            try:
                said(since, f"{t}/{name}.json", f"{t}/{name}", f"{t}/{old}.json", f"{t}/{old}", [],
                     *[f"{t}/table.tsv"] * bool(table))
            except SystemExit as e:
                return str(e.code)
            return ""

        def names(name):
            """The names of the constants of S that are not skipped, after a comparison with a count from above."""
            conf, d = f"{t}/{name}.json", f"{t}/{name}"
            k, ex = key(conf, d), Export(f"{d}/solution.ndjson")
            mine, old = (entries(f"{t}/{x}/solution.ndjson", key(f"{t}/{x}.json", f"{t}/{x}")[3]) for x in (name, "old"))
            everything = set(range(len(ex.decls)))
            same = {p for p in everything if all(mine[ex.names[n]] == old.get(ex.names[n]) for q in uses_all(ex, p)
                    for n in ex.decls[q][1])}
            assert skipped(d, k)[1] == same
            return {ex.names[ex.decls[p][1][0]] for p in everything - same}

        def uses_all(ex, p):
            """All constants that p uses, directly or through others, proofs included."""
            seen, todo = set(), {p}
            while todo:
                q = todo.pop()
                seen.add(q)
                todo |= ex.reach({q}, [], frozenset(range(len(ex.decls))) - {q})[1] - seen
            return seen

        def finish(name, n=3):
            conf, d = f"{t}/{name}.json", f"{t}/{name}"
            said(plan, conf, d, n, None)
            bad = said(run, conf, d, [])[0]
            return bad, *said(report, conf, d, [])

        folder("old", first)
        folder("new", first + "-- another text\n")
        assert "is not complete" in refused("new") or "no pieces" in refused("new")
        assert finish("old")[:2] == (0, 0)
        # the same content: nothing to check
        assert not refused("new") and names("new") == set()
        bad, open_, text = finish("new")
        assert not bad and not open_ and "; 0 checked here; together" in text and "in the earlier record, all accepted" in text
        # from here on the old export is packed; one with other bytes is refused
        path = f"{t}/old/solution.ndjson"
        subprocess.run(["gzip", path], check=True)
        shutil.copytree(f"{t}/old", f"{t}/other", copy_function=shutil.copy2)
        shutil.copy2(f"{t}/old.json", f"{t}/other.json")
        with gzip.open(f"{t}/other/solution.ndjson.gz", "ab") as h:
            h.write(b'{"meta":{}}\n')
        assert "is not the file that `export` wrote" in refused("new", "other")
        folder("again", first)
        assert not os.path.exists(path) and not refused("again") and names("again") == set() and not finish("again")[1]
        # the record made in this way serves the next text
        folder("next", first)
        assert not refused("next", "new") and not finish("next")[1]
        chain = earlier(f"{t}/next", key(f"{t}/next.json", f"{t}/next"))
        assert [n for _, n in chain] == [0, len(Export(f"{t}/next/solution.ndjson").decls)] and "commit old)" in chain[1][0]
        # right changes far below: a value, a proof, an inductive type; what uses them is checked again, the rest is skipped
        above = {"S.t", "S.use", "S.far", "S.s"}
        for name, a, b, changed in (
                ("value", "S.c : Nat := 2", "S.c : Nat := Nat.succ 1", {"S.c", "S.d"} | above),
                ("proof", "h.symm", "h ▸ rfl", {"S.use", "S.s"}),
                ("type", "(_ : 1 = S.d) (_ : S.I 1) : p := a", "(_ : 1 = S.d) (_ : S.I 1) : p := id a", {"S.far", "S.s"}),
                ("kind", "| mk : S.I 1", "| mk : S.I 1 | other : S.I 2", {"S.I", "S.w", "S.far", "S.s"})):
            assert a in first
            folder(name, first.replace(a, b))
            assert not refused(name)
            found = names(name)
            assert {n for n in found if n.startswith("S.")} == changed, (name, found)
            bad, open_, text = finish(name)
            assert not bad and not open_ and f"; {len(found)} checked here; together" in text, (name, text)
        # a chain: what the record `value` has checked, and what it had from `old`
        folder("third", first.replace("S.c : Nat := 2", "S.c : Nat := Nat.succ 1"))
        assert not refused("third", "value")
        bad, open_, text = finish("third")
        n = len(Export(f"{t}/value/solution.ndjson").decls)
        both = [skipped(f"{t}/{x}", key(f"{t}/{x}.json", f"{t}/{x}"))[1] for x in ("third", "value")]
        assert not open_ and len(both[0]) == n and [m for _, m in earlier(f"{t}/third", key(
            f"{t}/third.json", f"{t}/third"))] == [n - len(both[1]), len(both[1])]
        assert f"in 2 earlier record(s): {n - len(both[1])} in value.json (" in text
        # wrong ones: `S.c := S.c's type`, `S.d := 2`, a proof of another statement, a type that the proof has not
        def field(x, y, other):
            return lambda c, entry: c.__setitem__(x, entry[other][2 if y == "type" else 3][0])

        for name, edit in (("bad_value", ("S.c", field("value", "type", "S.c"))),
                           ("bad_below", ("S.d", field("value", "value", "S.c"))),
                           ("bad_proof", ("S.t", field("value", "value", "S.w"))),
                           ("bad_type", ("S.w", field("type", "type", "S.t")))):
            folder(name, first, edit)
            assert not refused(name) and names(name)
            bad, open_, text = finish(name)
            assert bad and open_ and "not complete" in text, name
        # an axiom
        folder("added", first.replace("theorem S.w : S.I 1 := S.I.mk", "axiom S.w : S.I 1"))
        assert "axioms that are not permitted: S.w" == refused("added")
        # the record: without the list, with another list, without a piece, with a line made with another list
        conf, d = f"{t}/value.json", f"{t}/value"
        with open(f"{d}/skipped.txt", encoding="utf-8") as h:
            whole = h.read()
        with open(f"{d}/verdicts.tsv", encoding="utf-8") as h:
            rows = h.read().splitlines(True)

        def verdict():
            try:
                return said(report, conf, d, [])
            except SystemExit as e:
                return 1, str(e.code)

        os.unlink(f"{d}/skipped.txt")
        assert "do not belong together" in verdict()[1]
        with open(f"{d}/skipped.txt", "w", encoding="utf-8") as h:
            h.write(whole.rsplit("\n", 2)[0] + "\n")
        assert "is not the file that `since` wrote" in verdict()[1]
        with open(f"{d}/skipped.txt", "w", encoding="utf-8") as h:
            h.write(whole)
        assert not verdict()[0]
        for less in (rows[:-1], rows[:-1] + [re.sub("skipped: ....", "skipped: 0000", rows[-1])],
                     [r for r in rows if "\tsince " not in r]):
            with open(f"{d}/verdicts.tsv", "w", encoding="utf-8") as h:
                h.writelines(less)
            assert verdict()[0]
        by_tables(folder, refused, finish, names, said, first, t)
        renamed(folder, refused, finish, t)
    print("self-test of `since` passed")
    return 0


def by_tables(folder, refused, finish, names, said, first, t):
    """The part of `self_test_since` on `table`: the table of the old export gives the same list as the export; a changed
    constant, one that only depends on it and one that is not in the old text are to be checked, a constant that the new
    text has no longer changes nothing; a wrong table or record is refused."""
    conf, d = f"{t}/old.json", f"{t}/old"

    def copy(name, source="old"):
        """The record `source` as another machine gets it: without the exports."""
        os.makedirs(f"{t}/{name}")
        shutil.copy2(f"{t}/{source}.json", f"{t}/{name}.json")
        for f in ("hashes.json", "verdicts.tsv", "entries.json.gz"):
            shutil.copy2(f"{t}/{source}/{f}", f"{t}/{name}/{f}")

    def edit(name, file, change):
        with open(f"{t}/{name}/{file}", encoding="utf-8") as h:
            text = h.read()
        assert change(text) != text
        with open(f"{t}/{name}/{file}", "w", encoding="utf-8") as h:
            h.write(change(text))

    def entry_table(name, change, sealed=()):
        """Changes the table; `sealed` are the files that get its new hash."""
        with gzip.open(f"{t}/{name}/entries.json.gz") as h:
            found = json.loads(h.read())
        change(found)
        text = json.dumps(found).encode()
        with gzip.open(f"{t}/{name}/entries.json.gz", "wb") as h:
            h.write(text)
        for f in sealed:
            edit(name, f, lambda s: s.replace(hashes_of(d)["table"], hashlib.sha256(text).hexdigest()))

    assert said(table, conf, d, [])[0] == 0
    copy("far")
    # `S.c` is changed, `S.d` and those above it only depend on it; `S.extra` is new; `S.alone` is there no longer
    changed = first.replace("S.c : Nat := 2", "S.c : Nat := Nat.succ 1")
    more = changed.replace("theorem S.alone : S.free 3 = 3 := rfl", "theorem S.extra : S.free 3 = 3 := rfl").replace(
        "S.alone⟩", "S.extra⟩")
    assert "S.alone" not in more and more.count("S.extra") == 2
    above = {"S.c", "S.d", "S.t", "S.use", "S.far", "S.s"}
    for name, text, found in (("same", first, set()), ("below", changed, above), ("less", more, above | {"S.extra"})):
        folder(name, text)
        listed = []
        for source in ("old", "far"):
            assert not refused(name, source)
            left = names(name)
            assert {n for n in left if n.startswith("S.")} == found, (name, source, left)
            listed.append(lines(f"{t}/{name}/skipped.txt"))
        assert listed[0] == listed[1]
        bad, open_, text = finish(name)
        assert not bad and not open_ and "read from its table " in text and f"; {len(left)} checked here; together" in text
    # a wrong value far below is found by the kernel
    folder("wrong", first, ("S.c", lambda c, entry: c.__setitem__("value", entry["S.c"][2][0])))
    assert not refused("wrong", "far") and finish("wrong")[1]
    # the table of a record that rests on an earlier one gives the same chain as its export
    assert said(table, f"{t}/below.json", f"{t}/below", [])[0] == 0
    copy("far_below", "below")
    folder("chain", changed)
    chains = []
    for source in ("below", "far_below"):
        assert not refused("chain", source)
        chains.append(([n for _, n in earlier(f"{t}/chain", key(f"{t}/chain.json", f"{t}/chain"))],
                       lines(f"{t}/chain/skipped.txt")))
    assert chains[0] == chains[1] and len(chains[0][0]) == 2 and all(chains[0][0])
    # refused: a table with another hash of a constant, or without one, as it stands and with its own hash in one file
    # or in both; the table of another export; a record that is incomplete or of another checker; a renaming
    other, both = (lambda x: x["constants"][-1].__setitem__(1, "0" * 32)), ["hashes.json", "verdicts.tsv"]
    less = lambda x: x["constants"].pop()

    def foreign(name, sealed=()):
        shutil.copy2(f"{t}/below/entries.json.gz", f"{t}/{name}/entries.json.gz")
        for f in sealed:
            edit(name, f, lambda s: s.replace(hashes_of(d)["table"], hashes_of(f"{t}/below")["table"]))

    unlike, no_line = "has not the hash `table`", "has no line of `table`"
    for name, change, why in (
            ("another", lambda n: entry_table(n, other), unlike), ("another_1", lambda n: entry_table(n, other, both[:1]), no_line),
            ("another_2", lambda n: entry_table(n, other, both), "does not give the hash `content`"),
            ("shorter", lambda n: entry_table(n, less), unlike),
            ("shorter_2", lambda n: entry_table(n, less, both), "does not give the hash `content`"),
            ("origin", lambda n: entry_table(n, lambda x: x["constants"][0].__setitem__(2, 1)), unlike),
            ("foreign", foreign, unlike), ("foreign_2", lambda n: foreign(n, both), "is of another record"),
            ("unbound", lambda n: edit(n, "hashes.json", lambda s: s.replace('"table"', '"other"')), unlike),
            ("incomplete", lambda n: edit(n, "verdicts.tsv", lambda s: "".join(
                l for l in s.splitlines(True) if "\ttable\t" not in l)), no_line),
            ("checker", lambda n: edit(n, "verdicts.tsv", lambda s: s.replace(key(conf, d)[4], "0" * 16)), no_line)):
        copy(name)
        change(name)
        assert why in refused("same", name), (name, refused("same", name))
    assert "needs the old export itself" in refused("same", "far", "S\tT\n")
    # no table of a record that is not complete
    folder("open", first)
    try:
        said(table, f"{t}/open.json", f"{t}/open", [])
        raise AssertionError("a table of an incomplete record")
    except SystemExit as e:
        assert "is not complete" in str(e.code) or "no pieces" in str(e.code)
    assert not os.path.exists(f"{t}/open/entries.json.gz")


def renamed(folder, refused, finish, t):
    """The part of `self_test_since` on `--renamed`: the same text in another module and namespace leaves nothing to check;
    each line that the table lacks, and each change of the text, is found; what the head says is refused is refused."""
    def text(n):
        return (f"def {n}.c : Nat := 2\ninductive {n}.I : Nat → Prop | mk : {n}.I 1\ntheorem {n}.w : {n}.I 1 := {n}.I.mk\n"
                f"private theorem {n}.p : {n}.c = 2 := rfl\ninstance : Inhabited (Fin 3) := ⟨2⟩\n"
                f"theorem {n}.q : (default : Fin 3) = 2 := rfl\ntheorem {n}.id.{{v}} (a : Sort v) (x : a) : x = x := rfl\n"
                f"theorem {n}.s : {n}.c = 2 ∧ {n}.I 1 ∧ (default : Fin 3) = 2 := {n}.id _ {n}.c ▸ ⟨{n}.p, {n}.w, {n}.q⟩\n")

    def left(name):
        """The constants to check, without the part of the name that the module and the namespace give."""
        conf, d = f"{t}/{name}.json", f"{t}/{name}"
        ex, skip = Export(f"{d}/solution.ndjson"), skipped(d, key(conf, d))[1]
        return {re.sub(r"^_private.*\.0\.|\bT\.U\.|_after\b.*", "", ex.names[own[0]])
                for p, (_, own, *_) in enumerate(ex.decls) if p not in skip}

    space, module, suffix = "S\tT.U\n", "module\tbefore\tafter\n", "suffix\t_before\t_other\t_after\n"
    table, instance = "# a comment\n" + space + module + suffix, "instInhabitedFinOfNatNat"
    folder("before", text("S"))
    assert finish("before")[:2] == (0, 0)
    folder("after", text("T.U"), goal="T.U.s")
    assert left_after(refused, left, "after", table) == set()
    bad, open_, said = finish("after")
    assert not bad and not open_ and "; 0 checked here" in said and "names changed by renaming.tsv" in said
    # without a line
    for less, found in ((module, {"p", "s"}), (suffix, {instance, "q", "s"}), (space, {"c", "I", "w", "p", "q", "id", "s"})):
        assert left_after(refused, left, "after", table.replace(less, "")) == found, (less, left("after"))
    # a change on purpose; the module has the name `after` for all of them, so that only the text differs
    for a, b, found in (("U.c : Nat := 2", "U.c : Nat := Nat.succ 1", {"c", "p", "s"}),
                        ("U.w : T.U.I 1 := T.U.I.mk", "U.w : T.U.I 1 := id T.U.I.mk", {"w", "s"}),
                        ("| mk : T.U.I 1", "| mk : T.U.I 1 | other : T.U.I 2", {"I", "w", "s"}),
                        ("⟨2⟩", "⟨Nat.succ 1, by decide⟩⟩", {instance, "q", "s"}),
                        ("T.U.c = 2 := rfl", "T.U.c = 2 := Eq.refl 2", {"p", "s"})):
        assert a in text("T.U")
        shutil.rmtree(f"{t}/after")
        folder("after", text("T.U").replace(a, b.replace("⟨Nat.succ 1, by decide⟩⟩", "⟨⟨Nat.succ 1, by decide⟩⟩")), goal="T.U.s")
        got = left_after(refused, left, "after", table)
        assert found <= got and not got & {"c", "I", "w", "p", "q", "id", "s", instance} - found, (b, got)
        assert not finish("after")[1]
    # a wrong proof is found, by the comparison and by the kernel
    shutil.rmtree(f"{t}/after")
    folder("after", text("T.U"), ("T.U.q", lambda c, entry: c.__setitem__("value", entry["T.U.w"][3][0])), goal="T.U.s")
    assert left_after(refused, left, "after", table) == {"q", "s"} and finish("after")[1]
    # refused
    for lines_, why in (("S.c\tT.U.w\n", "is not injective: S.c and S.w become T.U.w"), ("S.c\tEq.symm\nS.w\tEq.symm\n", "is not"),
                        ("S.c\tNat.add\n", "the kernel knows the new name"), ("Nat.add\tT.add\n", "the kernel knows this"),
                        ("S.c\tpropext\n", "or it is a permitted axiom"), ("v\tw\n", "a universe parameter: v becomes w"),
                        ("S.I.rec\tT.U.J\n", "a recursor does not keep its place"), ("S.c\n", "not a line of a table"),
                        ("S\tV\n", "two new names for S")):
        assert why in refused("after", "before", table + lines_), (lines_, refused("after", "before", table + lines_))
    assert "is not injective" in refused("after", "before", "S.c\tS.w\n")      # the new name is one that stays
    # an ending that an instance has only after the move; none where the name without it is there, or the new one is not
    with open(f"{t}/table.tsv", "w", encoding="utf-8") as h:
        h.write("S\tT\nsuffix\t\t_one\t_two\n")
    r = Renaming(f"{t}/table.tsv", {("T", "instA_two"), ("T", "instB"), ("T", "instB_two"), ("T", "c_two")})
    assert [written(r(("S", x, "_proof_1"))) for x in ("instA", "instB", "instC", "c")] == [
        "T.instA_two._proof_1", "T.instB._proof_1", "T.instC._proof_1", "T.c._proof_1"]
    # a record made in this way serves the next text, which has other names again
    shutil.rmtree(f"{t}/after")
    folder("after", text("T.U").replace("U.c : Nat := 2", "U.c : Nat := Nat.succ 1"), goal="T.U.s")
    n = len(left_after(refused, left, "after", table))
    assert not finish("after")[1]
    folder("last", text("V").replace("V.c : Nat := 2", "V.c : Nat := Nat.succ 1"), goal="V.s")
    assert not refused("last", "after", "T.U\tV\nmodule\tafter\tlast\nsuffix\t_after\t_last\n") and not finish("last")[1]
    size = len(Export(f"{t}/last/solution.ndjson").decls)
    assert [m for _, m in earlier(f"{t}/last", key(f"{t}/last.json", f"{t}/last"))] == [n, size - n]


def left_after(refused, left, name, table):
    """What is left to check in `name` after `since` against `before` with the table."""
    assert not (why := refused(name, "before", table)), why
    return left(name)


def self_test_gather():
    """Records of three machines put together: one with the same export, one whose export has other names of bound
    variables; what is refused, missing and double."""
    prefix = os.path.dirname(os.path.dirname(checker()))
    with tempfile.TemporaryDirectory() as t:
        conf = f"{t}/c.json"
        with open(conf, "w", encoding="utf-8") as h:
            json.dump({"challenge_module": "T", "solution_module": "T", "theorem_names": ["G.all"],
                       "permitted_axioms": ["propext"]}, h)

        def machine(name, lean, sources="1"):
            """A folder with the exports of `lean`, cut into three pieces, and the verdict of `compare`."""
            d = f"{t}/{name}"
            os.makedirs(d)
            env = dict(os.environ, LEAN_PATH=d, PATH=f"{prefix}/bin:{os.environ['PATH']}")
            with open(f"{d}/T.lean", "w", encoding="utf-8") as h:
                h.write(lean)
            subprocess.run([f"{prefix}/bin/lean", "-o", "T.olean", "T.lean"], check=True, cwd=d, env=env)
            made = {"config": sha(conf), "commit": f"of {name}", "compiled": {"T": sources}}
            for m in ("challenge", "solution"):
                with open(f"{d}/{m}.ndjson", "wb") as o:
                    subprocess.run([f"{prefix}/bin/leanexport", "T", "--", "G.all", "propext", "Nat.add"], stdout=o,
                                   check=True, env=env)
                st = os.stat(f"{d}/{m}.ndjson")
                made[m], made[m + "_file"] = sha(f"{d}/{m}.ndjson"), [st.st_size, st.st_mtime_ns]
            with open(f"{d}/hashes.json", "w", encoding="utf-8") as h:
                json.dump(made, h)
            with contextlib.redirect_stdout(io.StringIO()):
                record(d, key(conf, d) + ["compare", "accepted", "now"])
                plan(conf, d, 3, None)
                n = pieces(d)[-1][1]
            with open(f"{d}/pieces.txt", "w", encoding="utf-8") as h:
                h.write(f"0 {n - 2}\n{n - 2} {n - 1}\n{n - 1} {n}\n")
            return d

        def go(others, into=None):
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                try:
                    bad = gather(conf, into or a, others)
                except SystemExit as e:
                    bad = e.code
            return bad, out.getvalue()

        def edit(path, old, new):
            with open(path, encoding="utf-8") as h:
                text = h.read()
            assert old in text, old
            with open(path, "w", encoding="utf-8") as h:
                h.write(text.replace(old, new))

        lean = "theorem G.one (n : Nat) : n = n := rfl\ntheorem G.all : 1 = 1 ∧ 2 = 2 := ⟨G.one 1, G.one 2⟩\n"
        a, b = machine("a", lean), machine("b", lean)
        c = machine("c", lean.replace("n ", "m ").replace("= n", "= m"))
        other = machine("other", lean.replace("rfl", "Eq.refl (id n)"))
        assert hashes_of(a)["solution"] == hashes_of(b)["solution"] != hashes_of(c)["solution"]
        with contextlib.redirect_stdout(io.StringIO()):
            for d, chosen in ((a, ["1"]), (b, ["1", "2"]), (c, ["3"])):
                assert not run(conf, d, chosen)
        with open(f"{a}/verdicts.tsv", encoding="utf-8") as h:
            before = h.read()
        # another file: refused as long as the contents are not known to agree, and nothing is taken from `b` either
        assert go([b, c]) == ("nothing was written", f"{c}: refused: its solution export is another file; run `content` in "
                              "both folders\n")
        with contextlib.redirect_stdout(io.StringIO()):
            for d in (a, c, other):
                content(conf, d)
        assert hashes_of(a)["content"] == hashes_of(c)["content"] != hashes_of(other)["content"]
        assert "its solution export says something else" in go([other])[1]
        # unknown sources, another configuration, checker, export in a line, other pieces
        for file, old, new, why in (("hashes.json", '"compiled": ', '"unknown": ', "not known what it was made from"),
                                    ("hashes.json", '"config": "', '"config": "0', "another configuration"),
                                    ("verdicts.tsv", key(conf, a)[4], "0" * 16, "another checker"),
                                    ("verdicts.tsv", key(conf, b)[3], "0" * 16, "another export than"),
                                    ("pieces.txt", "0 ", "1 ", "other intervals")):
            edit(f"{b}/{file}", old, new)
            bad, text = go([b, c])
            assert bad == "nothing was written" and why in text, (why, text)
            edit(f"{b}/{file}", new, old)
        with open(f"{a}/verdicts.tsv", encoding="utf-8") as h:
            assert h.read() == before
        # the comparison of a preprint and a closed definition go with the lines
        extra = [key(conf, b) + ["paper " + "1" * 16, "accepted", "p.json", "solution export 2, of the same build", "now"],
                 key(conf, b) + [f"0 {pieces(b)[0][1]}", "accepted", 'closed: ["G.one"]', "now"]]
        with contextlib.redirect_stdout(io.StringIO()):
            for row in extra:
                record(b, row)
        # one piece missing, one double; then all; a second time nothing is added
        n = pieces(a)[-1][1]
        bad, text = go([b])
        assert bad == 1 and f"piece 1, constants 0 to {n - 3}: accepted 3 times: {a}, {b}, {b}\n" in text
        assert all("\t".join(row) in lines(f"{a}/verdicts.tsv") for row in extra)
        assert f"piece 3, constants {n - 1} to {n - 1}: missing\n2 of 3 pieces accepted\n" in text
        for d in (b, c):                    # their exports are not needed
            os.unlink(f"{d}/solution.ndjson")
        bad, text = go([c])
        assert bad == 0 and text.endswith("3 of 3 pieces accepted\n")
        with open(f"{a}/verdicts.tsv", encoding="utf-8") as h:
            all_ = h.read()
        assert all_.count("of the same content") == 1 and go([b, c])[0] == 0
        with open(f"{a}/verdicts.tsv", encoding="utf-8") as h:
            assert h.read() == all_
        edit(f"{a}/verdicts.tsv", "\t".join(extra[1]) + "\n", "")      # `report` refuses it: G.one is a theorem
        with contextlib.redirect_stdout(io.StringIO()):
            assert report(conf, a, []) == 0
        # the same export from other sources: the pieces are taken over, with their origin, and no other line; refused if
        # the solution export, the list of skipped constants or a closed definition is another one
        e, f = machine("e", lean), machine("f", lean, "2")
        with contextlib.redirect_stdout(io.StringIO()):
            content(conf, e), content(conf, f)
            assert not run(conf, e, ["1"]) and not run(conf, f, ["2", "3"])
            record(f, key(conf, f) + ["paper " + "1" * 16, "accepted", "p.json", "now"])
        with open(f"{e}/verdicts.tsv", encoding="utf-8") as h:
            before = h.read()
        for file, old, new, why in (
                ("hashes.json", hashes_of(f)["solution"], hashes_of(f)["solution"][:-1] + "x",
                 "other sources, and its solution export is"),
                ("verdicts.tsv", key(conf, f)[3], "0" * 16, "another export than"),
                ("verdicts.tsv", " s kernel", " s kernel\tskipped: " + "0" * 16, "a line has skipped other constants"),
                ("verdicts.tsv", " s kernel", " s kernel\tclosed: [\"G.one\"]", "a line has other closed definitions")):
            edit(f"{f}/{file}", old, new)
            bad, text = go([f], e)
            assert bad == "nothing was written" and why in text, (why, text)
            edit(f"{f}/{file}", new, old)
        with open(f"{f}/skipped.txt", "w", encoding="utf-8") as h:
            h.write("0 1 0\n")
        assert "it has skipped other constants" in go([f], e)[1]
        os.unlink(f"{f}/skipped.txt")
        with open(f"{e}/closed.txt", "w", encoding="utf-8") as h:
            h.write(f"{n - 1} {n} G.one\n")
        assert "a line has other closed definitions" in go([f], e)[1]
        os.unlink(f"{e}/closed.txt")
        with open(f"{e}/verdicts.tsv", encoding="utf-8") as h:
            assert h.read() == before
        assert go([f], e)[0] == 0 and go([f], e)[0] == 0
        rows = [r.split("\t") for r in lines(f"{e}/verdicts.tsv")]
        assert len(rows) == 4 and all(r[:5] == key(conf, e) for r in rows)
        assert sum("made at commit of f from other sources: T 2" in r[-2] for r in rows) == 2
        with contextlib.redirect_stdout(io.StringIO()):
            assert report(conf, e, []) == 0
        # a piece that was stopped
        os.unlink(f"{a}/verdicts.tsv")
        edit(f"{c}/verdicts.tsv", f"{n - 1} {n}\taccepted", f"{n - 1} {n}\tstopped by signal 9, no verdict")
        bad, text = go([c])
        assert bad == 1 and f"not accepted: stopped by signal 9, no verdict ({c})" in text and "1 of 3" not in text
    print("self-test of `gather` passed")
    return 0


def main(a):
    if not a or a[0] in ("-h", "--help"):
        print(__doc__)
        return 0
    if a == ["--self-test"]:
        return self_test() or self_test_paper() or self_test_closed() or self_test_since() or self_test_gather()
    if a[0] == "joint":
        joint(a[1], a[2:])
        return 0
    if a[0] == "recorded":
        at = a.index("--section") if "--section" in a else len(a)
        return recorded(a[1], a[2:at], target=a[at + 1] if at < len(a) else None)
    command, conf, d = a[:3]
    if command == "check":
        return check_all(conf, d, int(a[3]) if len(a) > 3 else None)
    if command == "export":
        export(conf, d)
        return 0
    if command == "compare":
        return compare(conf, d)
    if command == "content":
        content(conf, d)
        return 0
    if command == "table":
        return table(conf, d, a[3:])
    if command == "gather":
        return gather(conf, d, a[3:])
    if command == "report":
        return report(conf, d, a[3:])
    if command == "since":
        at = a.index("--renamed") if "--renamed" in a else len(a)
        return since(conf, d, a[3], a[4], a[5:at] + a[at + 2:], *a[at + 1:at + 2])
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
