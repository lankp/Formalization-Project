#!/usr/bin/env python3
"""Whether the statements of a configuration say what they said in an earlier text, read from the exports of the comparator.

    comparator_statements.py CONFIG DIR OLD OLDDIR [--renamed TABLE]
    comparator_statements.py --self-test

DIR and OLDDIR are folders of `comparator_pieces.py` with the solution exports of the new and of the old text; TABLE is the
table of its `since --renamed`.  Statements correspond by name, after the renaming.  Each is one of

* as before: its type is the same, and so is each constant below it: a theorem with its type, any other constant with its
  type and body;
* equal: the type or a constant below it is another one, for example because Lean found another instance, but the kernel
  accepts the new statement with the old one as its proof, which it does if and only if it finds the two equal by definition;
* not shown equal: the kernel does not accept this, or it cannot be asked.

For the second and the third the constants that differ are listed, with what only the old and only the new one names.  Of each
definition among them the kernel is also asked whether it is equal to the old one, over the same type.

How the kernel is asked.  The file for `leanchecker` has the constants of the new export that are needed, theorems as axioms;
copies of the old constants that differ or rest on one that does, under the names `before_the_move.NAME`, theorems as axioms;
and for a statement S the axiom `before_the_move.S` with the old type, and a theorem with the new type whose proof is this
axiom.  For a definition d of type T it is the theorem `(P : T → Prop) → P before_the_move.d → P d`, proved by the identity.
An axiom of the file is used only as the proof of the statement that it has by itself, so nothing is assumed about the answer.

What to know when reading the result.  TABLE is trusted for which statement corresponds to which.  A statement can be equal
although a definition below it is not shown equal, for example if a closed number comes out the same; the exit status is about
the statements only.
"""
import json
import os
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import comparator_pieces as cp  # noqa: E402

OLD = "before_the_move"
FIELDS = {**dict.fromkeys(cp.NAMES, "names"), **dict.fromkeys(cp.LEVELS, "levels"), **dict.fromkeys(cp.EXPRESSIONS, "exprs")}


def translated(x, maps, field=""):
    """A line of an export with its numbers changed by `maps`."""
    if isinstance(x, dict):
        return {k: translated(y, maps, k) for k, y in x.items()}
    if isinstance(x, list):
        return [translated(y, maps, field) for y in x]
    return maps[FIELDS[field]][x] if field in FIELDS and isinstance(x, int) and not isinstance(x, bool) else x


def own_names(ex, p):
    return [ex.names[n] for n in ex.decls[p][1]]


def used(ex, p):
    """What the type and the value of a constant name; of a theorem, its type alone."""
    kind, _, types, values, _ = ex.decls[p]
    found, seen, stack = set(), set(), list(types) + (list(values) if kind != "thm" else [])
    while stack:
        e = stack.pop()
        if e not in seen:
            seen.add(e)
            if e in ex.uses:
                found.add(ex.names[ex.uses[e]])
            stack += [x for x in (ex.a[e], ex.b[e], ex.third.get(e, cp.NONE)) if x != cp.NONE]
    return found


class File:
    """A file for the checker: constants of the new export, copies of old ones, and theorems."""

    def __init__(self, path):
        self.out, self.names, self.levels, self.exprs = open(path, "w", encoding="utf-8"), {(): 0}, 1, 0

    def line(self, d):
        self.out.write(json.dumps(d, separators=(",", ":"), ensure_ascii=False) + "\n")

    def name(self, parts):
        if parts not in self.names:
            pre, last = self.name(parts[:-1]), parts[-1]
            self.names[parts] = len(self.names)
            self.line({"in": self.names[parts], **({"num": {"i": last, "pre": pre}} if isinstance(last, int)
                                                   else {"str": {"pre": pre, "str": last}})})
        return self.names[parts]

    def level(self, d):
        self.line({"il": self.levels, **d})
        self.levels += 1
        return self.levels - 1

    def expr(self, d):
        self.line({"ie": self.exprs, **d})
        self.exprs += 1
        return self.exprs - 1

    def take(self, ex, wanted, open_, rename):
        """Writes the constants at the positions `wanted`; a theorem, and any other not in `open_`, with its type only.
        `rename` gives the new name, from the components.  Their entries, by position, in the numbering of this file."""
        marks = bytearray(len(ex.a))
        for p in wanted:
            stack = list(ex.decls[p][2]) + (list(ex.decls[p][3]) if p in open_ and ex.decls[p][0] != "thm" else [])
            while stack:
                e = stack.pop()
                if not marks[e]:
                    marks[e] = 1
                    stack += [x for x in (ex.a[e], ex.b[e], ex.third.get(e, cp.NONE)) if x != cp.NONE]
        maps, parts, position, found = {"names": {0: 0}, "levels": {0: 0}, "exprs": {}}, {0: ()}, 0, {}
        with cp.opened(ex.path) as f:
            for line in f:
                if line.startswith((b'{"app"', b'{"forallE"', b'{"const"')):
                    if not marks[int(line[line.rindex(b":") + 1:line.rindex(b"}")])]:
                        continue
                elif line.startswith(b'{"ie"') and not marks[int(line[6:line.index(b",")])]:
                    continue
                d = json.loads(line)
                if "in" in d:
                    s = d.get("str") or d["num"]
                    n = parts[d["in"]] = parts[s["pre"]] + (s["str"] if "str" in s else s["i"],)
                    maps["names"][d["in"]] = self.name(rename(n))
                elif "il" in d:
                    i = d.pop("il")
                    if "param" in d:
                        d = {"param": self.name(parts[d["param"]])}
                    else:
                        d = translated(d, maps)
                    maps["levels"][i] = self.level(d)
                elif "ie" in d:
                    i = d.pop("ie")
                    if marks[i]:
                        maps["exprs"][i] = self.expr(translated(d, maps))
                elif "meta" in d:
                    if not self.exprs:
                        self.line(d)
                else:
                    if position in wanted:
                        (kind, c), = d.items()
                        if kind == "thm" or position not in open_:
                            kind, c = "axiom", {"isUnsafe": False, **{k: c[k] for k in ("levelParams", "name", "type")}}
                        found[position] = translated(c, maps)
                        self.line({kind: found[position]})
                    position += 1
        return found

    def constant(self, name, params):
        return self.expr({"const": {"name": name, "us": [self.level({"param": u}) for u in params]}})

    def same_statement(self, k, new, old):
        """The theorem that has the type of the entry `new`, proved by the constant `old`."""
        name = self.name(("check", k))
        self.line({"thm": {"all": [name], "levelParams": new["levelParams"], "name": name, "type": new["type"],
                           "value": self.constant(old["name"], new["levelParams"])}})

    def same_definition(self, k, new, old):
        """`(P : T → Prop) → P old → P new`, proved by the identity."""
        name, x, us = self.name(("check", k)), self.name(("x",)), new["levelParams"]
        bind = lambda kind, t, body: self.expr({kind: {"binderInfo": "default", "body": body, "name": x, "type": t}})
        apply = lambda f, a: self.expr({"app": {"arg": a, "fn": f}})
        b0, b1, prop = self.expr({"bvar": 0}), self.expr({"bvar": 1}), self.expr({"sort": 0})
        predicate = bind("forallE", new["type"], prop)
        before, after = self.constant(old["name"], us), self.constant(new["name"], us)
        statement = bind("forallE", predicate, bind("forallE", apply(b0, before), apply(b1, after)))
        proof = bind("lam", predicate, bind("lam", apply(b0, before), b0))
        self.line({"thm": {"all": [name], "levelParams": us, "name": name, "type": statement, "value": proof}})


def ask(new, old, image, questions, wanted_new, wanted_old, log):
    """The answer of the kernel to `questions`, (kind, new position, old position): the number of the first that it rejects,
    None if it accepts all."""
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR")) as t:
        path = f"{t}/question.ndjson"
        f = File(path)
        statements_new, statements_old = ({q[i] for q in questions if q[0] == "statement"} for i in (1, 2))
        mine = f.take(new, wanted_new, wanted_new - statements_new, lambda n: n)
        theirs = f.take(old, wanted_old, wanted_old - statements_old, lambda n: image(n, wanted_old))
        for k, (kind, p, q) in enumerate(questions):
            (f.same_statement if kind == "statement" else f.same_definition)(k, mine[p], theirs[q])
        f.out.close()
        if cp.check(path, log)[0] == "accepted":
            return None
    with open(log, encoding="utf-8") as h:
        said = h.read()
    if not (m := re.search(r"while replaying declaration 'check\.(\d+)'", said)):
        sys.exit(f"the checker has not answered: {said[:1000]}")
    return int(m[1])


def compare(conf, d, before, olddir, table=None, say=print):
    """Prints the verdict on each statement; the numbers of statements as before, equal, and not shown equal."""
    k, k_old = cp.key(conf, d), cp.key(before, olddir)
    seen = set()
    mine = cp.entries(f"{d}/solution.ndjson", k[3], seen=seen)
    renaming = cp.Renaming(table or os.devnull, seen)
    theirs = cp.entries(f"{olddir}/solution.ndjson", k_old[3], renaming)
    renaming.verify(cp.KNOWN + cp.config(conf)["permitted_axioms"])
    if any(n[0] == OLD for n in seen if n):
        sys.exit(f"the new text has names below {OLD}")
    differs = lambda x, y: x is None or y is None or (x[1] != y[1] if x[1] and y[1] else x != y)
    new = cp.load(d, k)
    old = cp.load(olddir, k_old)
    moved = {cp.written(a): cp.written(b) for a, b in renaming.image.items()}
    # positions of the constants that differ, in both exports; then those that rest on them
    changed_new = {new.position(n) for n, x in mine.items() if differs(x, theirs.get(n))}
    changed_old = {p for p in range(len(old.decls)) if any(differs(theirs[moved[n]], mine.get(moved[n])) for n in own_names(old, p))}
    del mine, theirs
    above_new, above_old = (rests_on(ex, c) for ex, c in ((new, changed_new), (old, changed_old)))
    position_old = {moved[old.names[n]]: p for n, p in old.where.items()}
    same, open_ = [], []
    for s in cp.config(conf)["theorem_names"]:
        p, q = new.position(s), position_old.get(s)
        if q is not None and p not in above_new and q not in above_old:
            same.append(s)
        else:
            open_.append((s, p, q))
    say(f"{len(same)} of {len(same) + len(open_)} statements as before, with all constants below them")
    if not open_:
        return len(same), 0, 0

    def image(n, copied):
        """The name of an old constant in the file: a copy, or the new constant that is the same."""
        p = old.position(cp.written(n))
        return (OLD,) + renaming(n) if p is not None and p in copied else renaming(n)

    def closure(questions):
        """What a file for these questions needs of both exports."""
        _, reached = old.reach(set(), [q for _, _, q in questions])
        copies = {p for p in reached if p in above_old} | {q for _, _, q in questions}
        rest = {new.position(moved[n]) for p in copies for n in used(old, p) if old.position(n) not in copies}
        _, reached = new.reach(set(), [p for _, p, _ in questions] + list(rest) + list(cp.base(new, conf)))
        return reached, copies

    parts = {p: new.reach(set(), [p])[1] & changed_new - {p} for _, p, _ in open_}
    below = set().union(*parts.values())
    added = {p for p in below if own_names(new, p)[0] not in position_old}
    questions = [("statement", p, q) for _, p, q in open_ if q is not None and params(new, p) == params(old, q)]
    questions += [("definition", p, q) for p in sorted(below - added) for q in [position_old[own_names(new, p)[0]]]
                  if new.decls[p][0] == old.decls[q][0] == "def" and params(new, p) == params(old, q)]
    while questions and (k := ask(new, old, image, questions, *closure(questions), f"{d}/statements.log")) is not None:
        del questions[k]
    equal = {(kind, p) for kind, p, _ in questions}
    for s, p, q in open_:
        what = "equal by definition" if ("statement", p) in equal else "NOT SHOWN EQUAL"
        known = [n for x in sorted(parts[p]) if (n := own_names(new, x)[0]) in position_old]
        say(f"{s}: {what}; differ: {', '.join(known) or 'its type'}")
    if added:
        say(f"  {len(added)} constants below them that the old text does not use: "
            + ", ".join(own_names(new, p)[0] for p in sorted(added)))
    for p in sorted(below - added):
        n = own_names(new, p)[0]
        q, kind = position_old[n], new.decls[p][0]
        before_, after = {moved[x] for x in used(old, q)}, used(new, p)
        verdict = "a theorem, now of another type" if kind == "thm" else "not a definition"
        if kind == old.decls[q][0] == "def":
            verdict = "equal by definition" if ("definition", p) in equal else "NOT SHOWN EQUAL"
        say(f"  {n}: {verdict}; only before: {', '.join(sorted(before_ - after)) or '-'}; only now: "
            f"{', '.join(sorted(after - before_)) or '-'}")
    good = sum(kind == "statement" for kind, _ in equal)
    say(f"{good} statements with another term, equal by definition; {len(open_) - good} not shown equal")
    return len(same), good, len(open_) - good


def params(ex, p):
    """How many universe parameters a constant has, read from its line."""
    if not hasattr(ex, "universe"):
        ex.universe, position = {}, 0
        with cp.opened(ex.path) as f:
            for line in f:
                if line.startswith((b'{"def"', b'{"thm"', b'{"axiom"', b'{"opaque"', b'{"quot"', b'{"inductive"')):
                    c = json.loads(line)
                    c = next(iter(c.values()))
                    ex.universe[position] = len(c.get("levelParams", ()))
                    position += 1
    return ex.universe[p]


def rests_on(ex, changed):
    """The positions of `changed` and of all that rest on one of them: a theorem by its type, others by type and value."""
    found, flags = set(changed), bytearray(len(ex.a))
    ends = [x[4] for x in ex.decls[1:]] + [len(ex.a)]
    for p, (kind, _, types, values, start) in enumerate(ex.decls):
        for _ in range(2 if kind == "inductive" else 1):
            for e in range(start, ends[p]):
                if any(x != cp.NONE and flags[x] for x in (ex.a[e], ex.b[e], ex.third.get(e, cp.NONE))) or (
                        e in ex.uses and ex.where[ex.uses[e]] in found):
                    flags[e] = 1
            if any(flags[e] for e in types) or kind != "thm" and any(flags[e] for e in values):
                found.add(p)
    return found


def self_test():
    """Two small texts: a statement that stays, one whose instance is another but equal one, one whose definition says
    something else, one on which only a proof changes, and one on a private definition."""
    prefix = os.path.dirname(os.path.dirname(cp.checker()))
    text = """class {n}.C (a : Type) where
  one : a
  two : a
instance (priority := {i}) {n}.first : {n}.C Nat := ⟨1, 2⟩
instance (priority := {j}) {n}.second : {n}.C Nat := ⟨Nat.succ 0, 1 + 1⟩
def {n}.d : Nat := {n}.C.one
def {n}.e : Nat := {e}
theorem {n}.h : 1 = 1 := {h}
theorem {n}.p : {n}.h = {n}.h ∧ 1 = 1 := ⟨rfl, {n}.h⟩
theorem {n}.q.{{u}} (a : Type u) (x : a) : {n}.d = {n}.C.one ∧ x = x := ⟨rfl, rfl⟩
theorem {n}.r : {n}.e = {n}.e := rfl
theorem {n}.w : {n}.p = {n}.p := rfl
private def {n}.k : Nat := 7
private theorem {n}.l : {n}.k = 7 := rfl
theorem {n}.z : {n}.k = {n}.k := {n}.l.trans {n}.l.symm
"""
    with tempfile.TemporaryDirectory() as t:
        env = dict(os.environ, LEAN_PATH=t, PATH=f"{prefix}/bin:{os.environ['PATH']}")

        def folder(name, n, **values):
            os.makedirs(f"{t}/{name}")
            with open(f"{t}/{name}.lean", "w", encoding="utf-8") as h:
                h.write(text.format(n=n, **values))
            subprocess.run([f"{prefix}/bin/lean", "-o", f"{name}.olean", f"{name}.lean"], check=True, cwd=t, env=env)
            names = [f"{n}.{x}" for x in "pqrwz"]
            with open(f"{t}/{name}.json", "w", encoding="utf-8") as h:
                json.dump({"challenge_module": name, "solution_module": name, "theorem_names": names,
                           "permitted_axioms": ["propext"]}, h)
            hashes = {"config": cp.sha(f"{t}/{name}.json"), "commit": name}
            for m in ("challenge", "solution"):
                with open(f"{t}/{name}/{m}.ndjson", "wb") as o:
                    subprocess.run([f"{prefix}/bin/leanexport", name, "--"] + names + ["propext"], stdout=o, check=True, env=env)
                s = os.stat(f"{t}/{name}/{m}.ndjson")
                hashes[m], hashes[m + "_file"] = cp.sha(f"{t}/{name}/{m}.ndjson"), [s.st_size, s.st_mtime_ns]
            with open(f"{t}/{name}/hashes.json", "w", encoding="utf-8") as h:
                json.dump(hashes, h)

        def verdict(new, old, table):
            with open(f"{t}/table.tsv", "w", encoding="utf-8") as h:
                h.write(table)
            said = []
            return compare(f"{t}/{new}.json", f"{t}/{new}", f"{t}/{old}.json", f"{t}/{old}", f"{t}/table.tsv", said.append), said

        folder("before", "S", i=2, j=1, e="3", h="rfl")
        folder("same", "T.U", i=2, j=1, e="3", h="rfl")
        folder("after", "T.U", i=1, j=2, e="3", h="Eq.refl 1")
        folder("wrong", "T.U", i=1, j=2, e="4", h="rfl")
        table = "S\tT.U\nmodule\tbefore\t{}\n"
        assert verdict("same", "before", table.format("same"))[0] == (5, 0, 0)
        numbers, said = verdict("after", "before", table.format("after"))
        assert numbers == (4, 1, 0), said
        assert any(x.startswith("T.U.q: equal by definition; differ: T.U.d") for x in said), said
        assert any(x.startswith("  T.U.d: equal by definition; only before: T.U.first; only now: T.U.second") for x in said), said
        numbers, said = verdict("wrong", "before", table.format("wrong"))
        assert numbers == (3, 1, 1), said
        assert any(x.startswith("T.U.r: NOT SHOWN EQUAL; differ: T.U.e") for x in said), said
        assert any(x.startswith("  T.U.e: NOT SHOWN EQUAL") for x in said), said
        # without the table no name is found again
        assert verdict("same", "before", "")[0][2] == 5
        # nor a private name without the line `module`; here only the proof of `z` uses a private theorem
        numbers, said = verdict("same", "before", "S\tT.U\n")
        assert numbers == (4, 1, 0) and any(x.startswith("T.U.z: equal by definition") for x in said), (numbers, said)
    print("self-test passed")
    return 0


def main(a):
    if a == ["--self-test"]:
        return self_test()
    if len(a) not in (4, 6) or len(a) == 6 and a[4] != "--renamed":
        print(__doc__)
        return 2
    return 1 if compare(*a[:4], *a[5:6])[2] else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
