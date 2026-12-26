#!/usr/bin/env python3
"""Apply a rename table that moves declarations between namespaces to the Lean sources.

    scripts/apply_namespaces.py [--dry-run] [--out DIR] [--external DIR]... [--removed FILE]
                                <table.tsv>...
    scripts/apply_namespaces.py --self-test

The tables are those of `scripts/check_renames.py`: `old<TAB>new`, fully qualified names, `#`
starts a comment.  `scripts/apply_renames.py` rewrites the identifiers that are written with
their namespace; it cannot rewrite `namespace N` and `open N` when the declarations of `N` go to
several namespaces, nor see that a name found through an enclosing namespace is no longer found.
This script does that part, and is run first.  For every tracked `.lean` file outside
`StacksProject/` it

* gives each `namespace N ... end N` the namespace its declarations have in the table; a block
  whose namespace becomes the enclosing one turns into a section;
* resolves each identifier as Lean does (enclosing namespaces from the inside, then the opened
  ones) among the declarations of the modules the file imports, and replaces the namespaces of the
  table in `open` by the new namespaces that the identifiers in the scope of the command use;
* opens after `namespace` the new namespaces of the names that the enclosing old namespaces gave;
* writes the namespace at the use where a short name would denote two declarations, one of them
  possibly declared under an `--external` directory (AxiomMath, Mathlib), or another one than now;
* renames the identifiers whose last component changes, also in backticks in comments;
* deletes the declarations listed in the `--removed` file (`old<TAB>kept<TAB>…`) with their
  docstrings and tags, and writes the kept one at their uses; a `#check` or `#print axioms` line
  of one goes if the file has that line for the kept one.

It reads the text and not the compiler's data: names made by attributes and local variables that
have the name of a declaration are handled by rules, and what it misses is an error of the build.
With `--out DIR` the result is written under `DIR` and the sources are left alone.  The last line
counts the files changed; the lines before it are what has to be read by hand.
"""
import os
import re
import subprocess
import sys
from collections import defaultdict

from check_names import DECLARATION, IMPORT, TOKEN, declarations, mask_comments, prefixes, structure
from check_renames import InputError, load_table, rename_name

COMMAND = re.compile(r"^\S")


def inside_comment(text):
    """For each line of `text`, whether it begins inside a block comment."""
    result, depth = [], 0
    for line in text.split("\n"):
        result.append(depth > 0)
        for mark in re.findall(r"/-|-/|--.*", line):
            if mark == "/-":
                depth += 1
            elif mark == "-/" and depth:
                depth -= 1
            elif depth and mark not in ("/-", "-/"):  # `--` is text inside a block comment
                depth += mark.count("/-") - mark.count("-/")
    return result


class Scope:
    """A `namespace` or `section`, with the opened namespaces and the bound names it holds."""

    def __init__(self, kind, name, line):
        self.kind, self.name, self.line = kind, name, line
        self.opens, self.bound, self.new = [], set(), None


def close(stack, name):
    """Pop what `end name` closes; returns the scopes closed, innermost first."""
    closed, rest = [], name
    while stack:
        top = stack.pop()
        closed.append(top)
        if not rest or not top.name or rest == top.name:
            break
        if rest.endswith("." + top.name):
            rest = rest[:-len(top.name) - 1]
        else:
            break
    return closed


def enclosing(stack):
    return ".".join(s.name for s in stack if s.kind == "namespace")


BINDERS = [re.compile(r"[({⦃\[]\s*((?:[^\W\d][\w'!?]*\s+)+):(?!=)", re.UNICODE),
           re.compile(r"(?:\bfun|λ|∀|∃!?|\bintro|\brintro|\blet|\bhave|\bset|\bobtain|"
                      r"\brcases\b.*\bwith|"
                      r"⨁|∐|∑|∏|⋃|⋂|Σ|Π|\bfor)\s+((?:[⟨(\[{|,\s]*[^\W\d][\w'!?]*[⟩)\]},\s]*)+)",
                      re.UNICODE),
           re.compile(r"^\s+((?:[^\W\d][\w'!?]*\s+)+)(?::(?!=)|:=)", re.UNICODE)]


def bound_names(chunk):
    names = set()
    for pattern in BINDERS:
        for m in pattern.finditer(chunk):
            names.update(re.findall(r"[^\W\d][\w'!?]*", m.group(1), re.UNICODE))
    return names


class Library:
    """The declared names of the modules, what each module sees, and the table."""

    def __init__(self, texts, table, removed=()):
        self.texts, self.removed = texts, dict(removed)
        self.table = table | {old: rename_name(kept, table) for old, kept in self.removed.items()}
        self.code = {path: mask_comments(text) for path, text in texts.items()}
        self.found = {path: declarations(code) for path, code in self.code.items()}
        self.module = {path[:-5].replace("/", "."): path for path in texts}
        self.imports = {path: [self.module[m] for m in IMPORT.findall(text) if m in self.module]
                        for path, text in texts.items()}
        self.closure = {}
        self.names = {path: {n for _, n, _, _ in found} for path, found in self.found.items()}
        self.fields = self.renamed_fields()

    def renamed_fields(self):
        """Last components renamed in a unique way, for the notation `x.field`."""
        last = defaultdict(set)
        for old, new in self.table.items():
            if old not in self.removed and len(old.split(".")) > 2:
                last[old.split(".")[-1]].add(new.split(".")[-1])
        for names in self.names.values():
            for name in names:
                if name not in self.table:
                    last[name.split(".")[-1]].add(name.split(".")[-1])
        return {o: next(iter(n)) for o, n in last.items() if len(n) == 1 and n != {o}}

    def seen(self, path):
        """The files whose declarations `path` sees, itself included."""
        if path not in self.closure:
            result, todo = set(), [path]
            while todo:
                p = todo.pop()
                if p not in result:
                    result.add(p)
                    todo.extend(self.imports.get(p, ()))
            self.closure[path] = result
        return self.closure[path]


class Rewriter:
    """The rewriting of one file."""

    def __init__(self, library, path):
        self.lib, self.path = library, path
        self.lines = library.texts[path].split("\n")
        self.code = library.code[path].split("\n")
        self.old = set().union(*(library.names[p] for p in library.seen(path)))
        self.new = {rename_name(n, library.table): n for n in self.old
                    if n not in library.removed}
        self.deleted = set()
        self.spaces = {p for n in self.old for p in prefixes(n.rpartition(".")[0])}
        self.moved = {p for n in self.old if self.rename(n) != n
                      for p in prefixes(n.rpartition(".")[0])}
        self.edits, self.notes = defaultdict(list), []
        self.inserted, self.replaced = defaultdict(set), {}
        self.uses, self.others = [], []
        self.block = self.new_blocks()

    def rename(self, name):
        return rename_name(name, self.lib.table)

    def new_blocks(self):
        """The new namespace of each `namespace` command, by line."""
        votes, stack = defaultdict(lambda: defaultdict(int)), []
        heads = {number: (full, space) for number, full, _, space in self.lib.found[self.path]}
        result, order = {}, []
        for number, line in enumerate(self.code):
            command = structure(line)
            if command:
                if command[0] == "end":
                    close(stack, command[1])
                else:
                    stack.append(Scope(command[0], command[1], number))
                    if command[0] == "namespace":
                        order.append((number, enclosing(stack), enclosing(stack[:-1]),
                                      [s.line for s in stack[:-1] if s.kind == "namespace"]))
            elif number in heads:
                full, space = heads[number]
                if full in self.lib.removed:
                    continue
                extra = len(full.split(".")) - len(space.split(".")) if space else None
                if extra and full.startswith(space + "."):
                    target = self.rename(full).split(".")
                    if len(target) > extra:
                        for s in stack[::-1]:
                            if s.kind == "namespace":
                                votes[s.line][".".join(target[:-extra])] += 1
                                break
        for number, space, outer, parents in order:
            inner = [v for v in order if v[3] and v[3][-1] == number]
            if votes[number]:
                best = max(sorted(votes[number]), key=lambda k: votes[number][k])
            elif space in self.lib.table:
                best = self.lib.table[space]
            elif any(votes[v[0]] for v in inner):
                targets = []
                for v in inner:
                    if votes[v[0]]:
                        target = max(sorted(votes[v[0]]), key=lambda key: votes[v[0]][key])
                        extra = len(v[1].split(".")) - len(space.split("."))
                        targets.append(target.split(".")[:-extra] or target.split("."))
                best = ".".join(os.path.commonprefix(targets)) or self.rename(space)
            else:
                best = self.rename(space)
            result[number] = best
        return result

    # ---------------------------------------------------------------- resolution

    def lookup(self, parts, spaces, names):
        """The declaration that a prefix of `parts` denotes in one of `spaces`: name, length."""
        for k in range(len(parts), 0, -1):
            short = ".".join(parts[:k])
            for space in spaces:
                if space + "." + short in names:
                    return space + "." + short, k
        return None

    def resolve(self, name, stack):
        """`(declaration, components used, route)`; the route is a scope or an `open` command."""
        parts = name.split(".")
        if parts[0] == "_root_":
            found = next((k for k in range(len(parts), 1, -1)
                          if ".".join(parts[1:k]) in self.old), None)
            return (".".join(parts[1:found]), found - 1, None) if found else None
        for scope in stack[::-1]:
            if scope.kind == "namespace":
                outer = [s for s in stack[:stack.index(scope) + 1]]
                spaces = prefixes(enclosing(outer))
                found = self.lookup(parts, spaces, self.old)
                if found:
                    return found + (scope,)
                break
        for k in range(len(parts), 0, -1):
            full = ".".join(parts[:k])
            if full in self.old:
                return full, k, None
            for scope in stack[::-1]:
                for command in scope.opens[::-1]:
                    for space, only in command["spaces"]:
                        if space + "." + full in self.old and (not only or parts[0] in only):
                            return space + "." + full, k, command
        return None

    def open_words(self, word, stack):
        """The library's namespaces that `open word` opens here."""
        if word.startswith("_root_."):
            return [word[7:]] if word[7:] in self.spaces else []
        candidates = [p + "." + word for p in prefixes(enclosing(stack))] + [word]
        for scope in stack:
            for command in scope.opens:
                candidates += [space + "." + word for space, only in command["spaces"] if not only]
        return [c for c in dict.fromkeys(candidates) if c in self.spaces]

    # ---------------------------------------------------------------- the pass over the file

    def run(self):
        stack = [Scope("section", "", -1)]
        chunk_bound, heads = set(), {n: f for n, f, _, _ in self.lib.found[self.path]}
        n, i = len(self.code), 0
        while i < n:
            line = self.code[i]
            command = structure(line)
            if command:
                self.scope_command(command, i, stack)
                i += 1
                continue
            if COMMAND.match(line) or i == 0:
                j = i + 1
                while j < n and not COMMAND.match(self.code[j]):
                    j += 1
                chunk = "\n".join(self.code[i:j])
                chunk_bound = bound_names(chunk)
                opened = re.match(r"^open\s+(?!scoped\b|private\b)([^\n]*(?:\n[ \t]+[^\n]*)*)",
                                  chunk)
                if opened:
                    self.open_command(opened.group(1), i, j, stack)
                    i = j
                    continue
                if re.match(r"^variable\b", chunk):
                    stack[-1].bound |= chunk_bound
                if re.match(r"^(?:import|module|public (?:meta )?import|meta import)\b", chunk):
                    i = j
                    continue
            else:
                j = i + 1
            for k in range(i, j):
                self.tokens(k, stack, chunk_bound, heads.get(k))
            for scope in stack:
                scope.opens = [c for c in scope.opens if not c["once"] or c["armed"]]
                for c in scope.opens:
                    if c["once"] and not re.match(r"^(?:open|omit|include|@\[)", line):
                        c["armed"] = False
            for scope in stack:
                scope.opens = [c for c in scope.opens if not c["once"] or c["armed"]]
            i = j
        self.comments()
        return self.finish()

    def scope_command(self, command, i, stack):
        kind, name = command
        if kind == "end":
            closed = close(stack, name)
            words = [self.close_name(s) for s in closed[::-1]]
            text = ".".join(w for w in words if w)
            if name and any(s.kind == "namespace" for s in closed):
                self.replaced[i] = self.lines[i].replace("end " + name, ("end " + text).rstrip())
            return
        scope = Scope(kind, name, i)
        if kind == "namespace":
            outer = next((s.new for s in stack[::-1] if s.new), "")
            new = self.block[i]
            if outer and new == outer:
                scope.new, scope.written = outer, ("section", name.split(".")[-1])
            elif outer and new.startswith(outer + "."):
                scope.new, scope.written = new, ("namespace", new[len(outer) + 1:])
            elif outer:
                scope.new, scope.written = outer, ("section", name.split(".")[-1])
                self.notes.append(f"{i + 1}: the declarations of `{name}` go to `{new}`, outside "
                                  f"the enclosing `{outer}`")
            else:
                scope.new, scope.written = new, ("namespace", new)
            self.replaced[i] = " ".join(scope.written)
        stack.append(scope)

    @staticmethod
    def close_name(scope):
        return scope.written[1] if scope.kind == "namespace" else scope.name

    def open_command(self, words, i, j, stack):
        once = bool(re.search(r"\bin\s*$", words))
        words = re.sub(r"\bin\s*$", "", words)
        listed = re.match(r"^\s*(\S+)\s*\(([^)]*)\)\s*$", words, re.S)
        command = {"line": i, "end": j, "once": once, "armed": once, "spaces": [], "keep": [],
                   "needs": set(), "only": None, "new": []}
        if listed:
            spaces = self.open_words(listed.group(1), stack)
            command["only"] = listed.group(2).split()
            command["spaces"] = [(s, set(command["only"])) for s in spaces]
            if not spaces:
                command["keep"] = None
        else:
            for word in words.split():
                spaces = self.open_words(word, stack)
                changed = [s for s in spaces if self.touched(s)]
                command["spaces"] += [(s, None) for s in spaces]
                if not changed:
                    command["keep"].append(word)
        stack[-1].opens.append(command)
        command["external"] = [w for w in (command["keep"] or [])]
        self.inserted[("open", i)] = command

    def touched(self, space):
        """Whether a declaration of the namespace is renamed."""
        return space in self.moved

    def tokens(self, k, stack, bound, head):
        line = self.code[k]
        for m in TOKEN.finditer(line):
            name = m.group(2)
            if name[0] == "«" or line[:m.start()].endswith(("import ", "import all ")):
                continue
            head_match = DECLARATION.match(line) if head else None
            if head_match and m.start(2) == head_match.start(4):
                if head in self.lib.removed:
                    self.delete(k)
                    continue
                self.head(k, m, head, stack)
                continue
            first = name.split(".")[0]
            if first in bound or any(first in s.bound for s in stack):
                self.field(k, m, name)
                continue
            if m.start() and line[m.start() - 1] in "«.":
                continue
            found = self.resolve(name, stack)
            if found:
                self.use(k, m, name, found, stack)
            else:
                self.others.append({"line": k, "span": m.span(2), "text": name, "scopes": stack[:],
                                    "opens": [c for s in stack for c in s.opens]})
                self.field(k, m, name)

    def head(self, k, m, full, stack):
        written = m.group(2)
        new = self.rename(full)
        outer = next((s.new for s in stack[::-1] if s.new), "")
        if written.startswith("_root_."):
            text = "_root_." + new
        elif outer and new.startswith(outer + "."):
            text = new[len(outer) + 1:]
        elif outer:
            text = "_root_." + new
            self.notes.append(f"{k + 1}: `{new}` is declared inside `{outer}`")
        else:
            text = new
        if text != written:
            self.edits[k].append((m.start(2), m.end(2), text))

    def delete(self, k):
        """Delete the command at line `k` with the comment and the attributes above it."""
        start, stop = k, k + 1
        inside = inside_comment("\n".join(self.lines[:k]))
        while start and (self.lines[start - 1].strip() or (start < k and inside[start])):
            start -= 1
        while stop < len(self.lines) and not COMMAND.match(self.lines[stop]):
            stop += 1
        self.deleted.update(range(start, stop))

    def field(self, k, m, name):
        parts = name.split(".")
        if len(parts) > 1 and any(p in self.lib.fields for p in parts[1:]):
            text = ".".join(parts[:1] + [self.lib.fields.get(p, p) for p in parts[1:]])
            self.edits[k].append((m.start(2), m.end(2), text))

    def use(self, k, m, name, found, stack):
        old, count, route = found
        if old in self.lib.removed:
            start = k
            while start and not COMMAND.match(self.code[start]):
                start -= 1
            command = re.match(r"#(?:check|print axioms)\b", self.code[start])
            if command and re.search(re.escape(command.group()) + r"\s+@?"
                                     + re.escape(self.lib.removed[old]) + r"(?![\w.'!?])",
                                     self.lib.texts[self.path]):
                self.deleted.update(range(start, k + 1))
                return
        parts = name.split(".")
        root = parts[0] == "_root_"
        rest = [self.lib.fields.get(p, p) for p in parts[count + root:]]
        self.uses.append({"line": k, "span": m.span(2), "text": name, "old": old, "count": count,
                          "rest": rest, "route": route, "root": root,
                          "scopes": stack[:], "opens": [c for s in stack for c in s.opens]})

    def captured(self, use):
        """A name that is not the library's, but could be read as one after the renaming."""
        if use["text"].startswith("_root_."):
            return
        inside, opened = self.visible(use)
        spaces = inside + [s for s, only in opened if not only]
        found = self.lookup(use["text"].split("."), spaces, self.new)
        if not found or self.new[found[0]] == found[0]:
            return
        parts = use["text"].split(".")
        for words in [w for c in use["opens"][::-1] for w in c["external"]] + [""]:
            for k in range(len(parts), 0, -1):
                full = ".".join(([words] if words else []) + parts[:k])
                if full in EXTERNAL:
                    text = ".".join(([] if words else ["_root_"]) + [full] + parts[k:])
                    self.edits[use["line"]].append((*use["span"], text))
                    self.notes.append(f"{use['line'] + 1}: `{use['text']}` is written `{text}`, "
                                      f"since `{found[0]}` could take its place")
                    return

    # ---------------------------------------------------------------- the new text

    def finish(self):
        self.uses = [u for u in self.uses if u["line"] not in self.deleted]
        for use in self.uses:
            self.place(use)
        self.ambiguous()
        for use in self.others:
            self.captured(use)
        for use in self.uses:
            if use["form"] != use["text"]:
                self.edits[use["line"]].append((*use["span"], use["form"]))
        out = []
        opens = {c["line"]: c for key, c in self.inserted.items() if key[0] == "open"}
        after = defaultdict(set)
        for key, value in self.inserted.items():
            if key[0] == "after":
                after[key[1]] |= value
        skip = -1
        for k, line in enumerate(self.lines):
            if k < skip or k in self.deleted:
                continue
            if k in opens and self.open_text(opens[k]) is not None:
                command = opens[k]
                out += self.open_text(command)
                end = command["end"]
                while end > k + 1 and not self.lines[end - 1].strip():
                    end -= 1
                out += self.comment_tail(k + 1, end)
                skip = end
                continue
            if k in self.replaced:
                line = self.replaced[k]
            elif self.edits[k]:
                for start, stop, text in sorted(set(self.edits[k]), reverse=True):
                    line = line[:start] + text + line[stop:]
            out.append(line)
            if after[k]:
                out += [""] + wrap("open", sorted(after[k]))
        return "\n".join(out)

    def comment_tail(self, start, stop):
        """The comment lines inside the lines of an `open` command."""
        return [self.lines[k] for k in range(start, stop) if not self.code[k].strip()]

    def visible(self, use):
        """The new namespaces that enclose a use, and those opened there."""
        inside = prefixes(next((s.new for s in use["scopes"][::-1] if s.new), ""))
        opened = []
        for command in use["opens"]:
            opened += [(s, None) for s in command["needs"]]
            opened += [(s, only) for s, only in command["new"]]
            opened += [(s, only) for s, only in command["spaces"]
                       if only is None and not self.touched(s)]
        for scope in use["scopes"]:
            opened += [(s, None) for s in self.inserted.get(("after", scope.line), ())]
        return inside, opened

    def place(self, use):
        """Choose the text of a use and note the namespace that has to be opened for it."""
        new, count = self.rename(use["old"]), use["count"]
        parts = new.split(".")
        rest = ["_root_"] if use["root"] else []
        if use["root"] or use["old"].count(".") + 1 == count or count >= len(parts):
            use["short"], use["form"] = None, ".".join(rest + parts + use["rest"])
            return
        inside, opened = self.visible(use)
        parent = ".".join(parts[:-1])
        if parent in inside and parent not in self.new:
            count = 1
        short = ".".join(parts[-count:])
        space = ".".join(parts[:-count])
        use["short"], use["space"] = short, space
        use["form"] = ".".join([short] + use["rest"])
        if space in inside or space in [s for s, only in opened if not only]:
            return
        route = use["route"]
        if isinstance(route, dict) and route["only"] is not None:
            route["new"].append((space, short.split(".")[0]))
        elif isinstance(route, dict):
            route["needs"].add(space)
        else:
            self.inserted[("after", route.line)].add(space)

    def ambiguous(self):
        for use in self.uses:
            if use["short"] is None:
                continue
            inside, opened = self.visible(use)
            new, short = self.rename(use["old"]), use["short"]
            first = next((s + "." + short for s in inside if s + "." + short in self.new), None)
            if first == new:
                continue
            others = {s + "." + short for s, only in opened
                      if not only and s + "." + short in self.new} - {new}
            words = [w for c in use["opens"] for w in c["external"]]
            others |= {w + "." + short for w in words if w + "." + short in EXTERNAL}
            others |= {short} & EXTERNAL
            if first or others:
                root = inside and inside[-1] == new.split(".")[0]
                form = new.split(".", 1)[1] if root else new
                if root and any(s + "." + f in self.new for s in inside[:-1]
                                for f in (form, form.split(".")[0])):
                    form = new
                use["form"] = ".".join([form] + use["rest"])
                use["qualified"] = True

    def open_text(self, command):
        """The lines that replace an `open` command; `None` when it stays."""
        if command["keep"] is None:
            return None
        tail = " in" if command["once"] else ""
        if command["only"] is not None:
            if not any(self.touched(s) for s, _ in command["spaces"]):
                return None
            groups = defaultdict(list)
            for space, name in command["new"]:
                if name not in groups[space]:
                    groups[space].append(name)
            lines = []
            for space in sorted(groups):
                lines += wrap("open", [space, "(" + " ".join(groups[space]) + ")"], tail)
            return lines
        if not any(self.touched(s) for s, _ in command["spaces"]):
            return None
        words = command["keep"] + sorted(command["needs"])
        return wrap("open", words, tail) if words else []

    def comments(self):
        """Short names in backticks in comments, when the table changes their last component."""
        changed = defaultdict(set)
        for name in self.old:
            changed[name.split(".")[-1]].add(self.rename(name).split(".")[-1])
        for k, line in enumerate(self.lines):
            code = self.code[k]
            for m in re.finditer(r"`([^`\s]+)`", line):
                if code[m.start():m.end()].strip():
                    continue
                name = m.group(1)
                if "." not in name and len(changed.get(name, ())) == 1 and changed[name] != {name}:
                    self.edits[k].append((m.start(1), m.end(1), next(iter(changed[name]))))


EXTERNAL = set()


def wrap(word, words, tail=""):
    """`word words…` on lines of at most 100 characters."""
    lines, current = [], word
    for w in words:
        if len(current) + 1 + len(w) + len(tail) > 100:
            lines.append(current)
            current = "  " + w
        else:
            current += " " + w
    return lines + [current + tail]


def rewrite_all(texts, table, removed=()):
    """The new texts and the remarks, by path."""
    library = Library(texts, table, removed)
    result, notes, qualified = {}, {}, 0
    for path in texts:
        rewriter = Rewriter(library, path)
        result[path] = rewriter.run()
        notes[path] = rewriter.notes
        qualified += sum(1 for u in rewriter.uses if u.get("qualified"))
    return result, notes, qualified


def external_names(directories):
    """The full names declared under the directories."""
    names = set()
    for directory in directories:
        for folder, _, files in os.walk(directory):
            for name in files:
                if name.endswith(".lean"):
                    with open(os.path.join(folder, name), encoding="utf-8") as f:
                        text = f.read()
                    names.update(full for _, full, private, _ in declarations(mask_comments(text))
                                 if not private)
    return names


# --------------------------------------------------------------------------- self-test

SELF_TEST_TABLE = """
Old.Spaces.D	New.Space.D
Old.Spaces.Perf	New.Space.Perf
Old.Spaces.Perf.shift	New.Space.Perf.shift
Old.Spaces.Duality.dual	New.Duality.dual
Old.Spaces.Duality.dual_paper	New.Duality.dual_dual
Old.Spaces.Mates.dual	New.Mates.dual
Old.Spaces.Mates.sq	New.Mates.sq
"""
SELF_TEST = {
    "FourierMukai/A.lean": ("""namespace Old.Spaces
/-- `D`. -/
def D := 1
def Perf := D
theorem Perf.shift : Perf = Perf := rfl

/-- `Perf` again.

Source statement: the same. -/
@[simp]
def twin :=
  D

end Old.Spaces
""", """namespace New.Space
/-- `D`. -/
def D := 1
def Perf := D
theorem Perf.shift : Perf = Perf := rfl

end New.Space
"""),
    "FourierMukai/B.lean": ("""import FourierMukai.A
open Category Old.Spaces
namespace Old.Spaces.Duality
def dual := D
/-- See `dual_paper`. -/
theorem dual_paper (D : Nat) : dual = Spaces.Perf := D
end Old.Spaces.Duality
""", """import FourierMukai.A
open Category
namespace New.Duality

open New.Space
def dual := D
/-- See `dual_dual`. -/
theorem dual_dual (D : Nat) : dual = Space.Perf := D
end New.Duality
"""),
    "FourierMukai/C.lean": ("""import FourierMukai.B
namespace Old.Spaces
namespace Mates
def dual := Duality.dual
section
open Duality in
def sq := twin + dual_paper
end
end Mates
end Old.Spaces
open Old.Spaces Old.Spaces.Duality Old.Spaces.Mates
example := Old.Spaces.Duality.dual + sq + D
example := dual_paper
open Old.Spaces.Duality (dual_paper) in
example := dual_paper
#check @twin
#check @Old.Spaces.Perf
#print axioms twin
""", """import FourierMukai.B
namespace New
namespace Mates

open New.Space
def dual := Duality.dual
section
open New.Duality in
def sq := Perf + dual_dual
end
end Mates
end New
open New.Duality New.Mates New.Space
example := New.Duality.dual + sq + D
example := dual_dual
example := dual_dual
#check @New.Space.Perf
#print axioms Perf
"""),
}


def self_test():
    texts = {path: old for path, (old, _) in SELF_TEST.items()}
    result, _, _ = rewrite_all(texts, load_table(SELF_TEST_TABLE.splitlines()),
                               {"Old.Spaces.twin": "Old.Spaces.Perf"})
    failures = 0
    for path, (_, expected) in SELF_TEST.items():
        if result[path] != expected:
            failures += 1
            print(f"self-test: {path}: expected\n{expected}\ngot\n{result[path]}")
    print("apply_namespaces: self-test " + ("failed" if failures else "passed"))
    return 1 if failures else 0


def main(argv):
    args, external, out, dry, removed = argv[1:], [], None, False, {}
    if args == ["--self-test"]:
        return self_test()
    tables = []
    while args:
        word = args.pop(0)
        if word == "--external" and args:
            external.append(args.pop(0))
        elif word == "--removed" and args:
            for line in open(args.pop(0), encoding="utf-8"):
                if line.strip() and not line.startswith("#"):
                    old, kept = line.split("\t")[:2]
                    removed[old] = kept
        elif word == "--out" and args:
            out = args.pop(0)
        elif word == "--dry-run":
            dry = True
        else:
            tables.append(word)
    if not tables:
        print(__doc__)
        return 2
    try:
        lines = [line for t in tables for line in open(t, encoding="utf-8").read().splitlines()]
        table = load_table(lines)
    except (InputError, OSError) as error:
        print(f"apply_namespaces: {error}")
        return 2
    EXTERNAL.update(external_names(external))
    paths = subprocess.run(["git", "ls-files", "*.lean", ":!StacksProject"], check=True,
                           capture_output=True, text=True).stdout.split()
    texts = {p: open(p, encoding="utf-8").read() for p in paths}
    result, notes, qualified = rewrite_all(texts, table, removed)
    changed = 0
    for path in paths:
        for note in notes[path]:
            print(f"{path}:{note}")
        if result[path] != texts[path]:
            changed += 1
        if out or (not dry and result[path] != texts[path]):
            target = os.path.join(out, path) if out else path
            os.makedirs(os.path.dirname(target), exist_ok=True)
            with open(target, "w", encoding="utf-8") as f:
                f.write(result[path])
    print(f"apply_namespaces: {changed} of {len(paths)} files changed, {qualified} uses written "
          "with their namespace" + (" (dry run)" if dry or out else ""))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
