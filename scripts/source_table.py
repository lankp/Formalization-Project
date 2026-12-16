#!/usr/bin/env python3
"""The numbered results of a source, read from its TeX (AGENTS.md, "Sources and Tags").

    scripts/source_table.py TEX              the table of the numbered results of TEX
    scripts/source_table.py OLD.tex NEW.tex  what changed between two versions
    scripts/source_table.py --self-test

`tex_results` reads a TeX file into its numbered environments, in order; `scripts/tags.py` uses
it to check the tags against the manuscripts in `manuscripts/`.  A row of the table gives

* `kind`, `title`, `number`: the environment, its printed name, and its number, computed from
  the TeX (`\\newtheorem`, `\\numberwithin`, `\\section`, `\\appendix`), never typed; a numbered
  equation whose label begins with `def:` is a definition displayed as an equation;
* `label`: its own label, `-` if it has none;
* `items`: the labels of the items of its first-level enumeration with their numbers
  (`lem:b1=(1),lem:b2=(2)`), `-` if none;
* `fingerprint`: the first 16 hexadecimal digits of the SHA-256 of the statement's text, with
  comments and `\\label`s removed and white space collapsed.  It changes exactly when the
  statement's wording does, not with renumbering, comments or layout.

With two versions (`git show <commit>:manuscripts/<KEY>/main.tex` gives an older
one), the script lists the results added, removed, renumbered and reworded, by label, and those
without a label by their statement: a reworded result is one whose Lean statement is read again
against the new text (`ORCHESTRATOR.md`, "Manuscripts").  It reads the numbered results only: a
change of the text between them (a standing hypothesis, a definition in running text) is found
with `diff`.
"""
import hashlib
import re
import sys

HEADER = ["kind", "title", "number", "label", "items", "fingerprint"]


class InputError(Exception):
    pass


class Result:
    """A numbered environment of a TeX source."""

    def __init__(self, kind, title, number):
        self.kind, self.title, self.number = kind, title, number
        self.label = None
        self.items = {}  # label of an item of a first-level enumeration -> "(k)"
        self.start = self.stop = None  # the statement's text in the comment-free TeX
        self.fingerprint = None

    def name(self):
        return f"{self.title} {self.number}"


def strip_comment(line):
    return re.sub(r"(?<!\\)%.*", "", line)


LABEL = re.compile(r"\\label(?:\[[^\]]*\])?\{([^}]*)\}")


def fingerprint(text):
    return hashlib.sha256(" ".join(LABEL.sub("", text).split()).encode("utf-8")).hexdigest()[:16]


def tex_results(text):
    """The numbered environments of a TeX source, in order, each with its fingerprint."""
    lines = [strip_comment(line) for line in text.split("\n")]
    source = "\n".join(lines)
    starts = [0]
    for line in lines:
        starts.append(starts[-1] + len(line) + 1)
    envs = {}  # environment -> (counter, title)
    within = {}  # counter -> the sectioning level that resets it
    for m in re.finditer(r"\\newtheorem(\*?)\{([^}]+)\}(?:\[([^\]]+)\])?\{([^}]*)\}"
                         r"(?:\[([^\]]+)\])?", source):
        star, env, shared, title, parent = m.groups()
        if star:
            continue
        envs[env] = (shared or env, title)
        if parent:
            within[env] = parent
    for m in re.finditer(r"\\numberwithin\{([^}]+)\}\{([^}]+)\}", source):
        within[m.group(1)] = m.group(2)
    for counter, level in within.items():
        if level != "section":
            raise InputError(f"the counter `{counter}` is numbered within `{level}`: "
                             "only `section` is handled")
    counters = {counter: 0 for counter, _ in envs.values()}
    results = []
    section, appendix = 0, False
    current, depth, item = None, 0, 0
    equation, equation_start, defined = 0, None, None  # the counter; an open `equation`
    token = re.compile(r"\\appendix\b|\\section\{|\\begin\{([^}]+)\}|\\end\{([^}]+)\}|\\item\b"
                       r"|\\setcounter\{enumi\}\{(\d+)\}|" + LABEL.pattern)
    for number, line in enumerate(lines, 1):
        offset = starts[number - 1]
        for m in token.finditer(line):
            text_ = m.group(0)
            if text_.startswith("\\appendix"):
                appendix, section = True, 0
            elif text_.startswith("\\section"):
                section += 1
                for counter in counters:
                    if within.get(counter) == "section":
                        counters[counter] = 0
                if within.get("equation") == "section":
                    equation = 0
            elif text_.startswith("\\begin"):
                env = m.group(1)
                if env in envs and current is None:
                    counter, title = envs[env]
                    counters[counter] += 1
                    prefix = ""
                    if within.get(counter) == "section":
                        prefix = (chr(64 + section) if appendix else str(section)) + "."
                    current = Result(env, title, f"{prefix}{counters[counter]}")
                    current.start = offset + m.end()
                    results.append(current)
                    depth, item = 0, 0
                elif current is not None and env in ("enumerate", "itemize"):
                    depth += 1
                elif env == "equation":
                    equation += 1
                    equation_start = offset + m.end()
            elif text_.startswith("\\end"):
                env = m.group(2)
                if env == "equation":
                    equation_start = None
                    if defined is not None:
                        defined.stop, defined = offset + m.start(), None
                if current is not None and env == current.kind:
                    current.stop, current = offset + m.start(), None
                elif current is not None and env in ("enumerate", "itemize"):
                    depth -= 1
            elif text_.startswith("\\item"):
                if current is not None and depth == 1:
                    item += 1
            elif text_.startswith("\\setcounter"):
                if current is not None and depth == 1:
                    item = int(m.group(3))
            else:
                label = m.group(4)
                if current is None and equation_start is not None and label.startswith("def:"):
                    # a definition displayed as a numbered equation (GL26: `def:pec`)
                    prefix = ""
                    if within.get("equation") == "section":
                        prefix = (chr(64 + section) if appendix else str(section)) + "."
                    defined = Result("equation", "Equation", f"({prefix}{equation})")
                    defined.label, defined.start = label, equation_start
                    results.append(defined)
                    continue
                if current is None or re.match(r"(eq|diag|cond|fig|tab|ft)[:_]", label):
                    continue
                if depth == 0 and item == 0 and current.label is None:
                    current.label = label
                elif depth == 1 and item > 0:
                    current.items.setdefault(label, f"({item})")
    for r in results:
        r.fingerprint = fingerprint(source[r.start:r.stop] if r.stop is not None else "")
    return results


def write_table(source, results, tex_text):
    """The table of `results`, the numbered results of the TeX `tex_text` of `source`."""
    out = [f"# The numbered results of {source}, read by scripts/source_table.py.",
           "# The SHA-256 of the TeX identifies the version.",
           f"# tex-sha256 {hashlib.sha256(tex_text.encode('utf-8')).hexdigest()}",
           "\t".join(HEADER)]
    for r in results:
        for label in [r.label or "-", *r.items]:
            if re.search(r"[\t,=\s]", label):
                raise InputError(f"{r.name()}: the label `{label}` contains a tab, comma, `=` "
                                 "or space")
        items = ",".join(f"{label}={part}" for label, part in r.items.items()) or "-"
        out.append("\t".join([r.kind, r.title, r.number, r.label or "-", items, r.fingerprint]))
    return "\n".join(out) + "\n"


def labels(results):
    """The labels of `results` and of their items."""
    out = set()
    for r in results:
        out |= ({r.label} if r.label else set()) | set(r.items)
    return out


def compare(old, new):
    """What changed, by label, from the results `old` to the results `new`."""
    before = {r.label: r for r in old if r.label}
    after = {r.label: r for r in new if r.label}
    lines = [f"added {after[k].name()}: {k}" for k in after if k not in before]
    lines += [f"removed {before[k].name()}: {k}" for k in before if k not in after]
    for k in after:
        if k in before:
            if before[k].name() != after[k].name():
                lines.append(f"renumbered {before[k].name()} -> {after[k].name()}: {k}")
            if before[k].fingerprint != after[k].fingerprint:
                lines.append(f"reworded {after[k].name()}: {k}")
    # A result without a label is followed by its statement: the same fingerprint is the same
    # result (renumbered if its number moved); what is left is reworded if its number is on both
    # sides, and added or removed otherwise.
    old_plain = [r for r in old if not r.label]
    new_plain = [r for r in new if not r.label]
    pool = {}
    for r in old_plain:
        pool.setdefault(r.fingerprint, []).append(r)
    left = []
    for r in new_plain:
        if pool.get(r.fingerprint):
            was = pool[r.fingerprint].pop(0)
            if was.name() != r.name():
                lines.append(f"renumbered {was.name()} -> {r.name()}: (no label)")
        else:
            left.append(r)
    gone = {r.name(): r for rs in pool.values() for r in rs}
    for r in left:
        kind = "reworded" if gone.pop(r.name(), None) else "added"
        lines.append(f"{kind} {r.name()}: (no label)")
    lines += [f"removed {name}: (no label)" for name in gone]
    return lines


SELF_TEX = r"""
\newtheorem{theorem}{Theorem}[section]
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{remark}[theorem]{Remark}
\newtheorem{lemma-definition}[theorem]{Lemma-Definition}
\newtheorem*{ack}{Acknowledgments}
\section{One}
\begin{theorem}\label{thm:a} % \label{thm:commented}
  \begin{equation}\label{eq:one} x \end{equation}
\end{theorem}
\begin{remark}\label{rem:r} \end{remark}
\section{Two}
\begin{lemma}\hfill
  \begin{enumerate}
    \item \label[lemma]{lem:b1} first
    \item \label[lemma]{lem:b2} second
      \begin{enumerate} \item \label{lem:nested} \end{enumerate}
  \end{enumerate}
\end{lemma}
\begin{lemma}
  \label{lem:c}
  \begin{enumerate} \item \label{lem:c1} x \end{enumerate}
  \begin{enumerate} \setcounter{enumi}{3} \item \label{lem:c4} y \end{enumerate}
\end{lemma}
\begin{lemma} no label \end{lemma}
\begin{ack} thanks \end{ack}
\appendix
\section{App}
\begin{lemma-definition}\label{def:d} \end{lemma-definition}
\begin{equation}\label{def:e} E \end{equation}
"""


def self_test():
    failures = 0

    def expect(name, got, want):
        nonlocal failures
        if got != want:
            failures += 1
            print(f"FAIL {name}: got {got!r}, expected {want!r}")

    results = tex_results(SELF_TEX)
    expect("numbers", [(r.title, r.number, r.label) for r in results],
           [("Theorem", "1.1", "thm:a"), ("Remark", "1.2", "rem:r"), ("Lemma", "2.1", None),
            ("Lemma", "2.2", "lem:c"), ("Lemma", "2.3", None),
            ("Lemma-Definition", "A.1", "def:d"), ("Equation", "(2)", "def:e")])
    expect("items", [r.items for r in results[2:4]],
           [{"lem:b1": "(1)", "lem:b2": "(2)"}, {"lem:c1": "(1)", "lem:c4": "(4)"}])
    expect("table", write_table("P", results, SELF_TEX).split("\n")[3:5],
           ["\t".join(HEADER), "theorem\tTheorem\t1.1\tthm:a\t-\t" + results[0].fingerprint])
    expect("labels", sorted(labels(results)), ["def:d", "def:e", "lem:b1", "lem:b2", "lem:c", "lem:c1",
                                      "lem:c4", "rem:r", "thm:a"])
    layout = SELF_TEX.replace(r"\label{thm:a} % \label{thm:commented}",
                              "% a comment\n\\label{thm:renamed}\n").replace("  ", "    ")
    expect("layout, comments and labels", [r.fingerprint for r in tex_results(layout)],
           [r.fingerprint for r in results])
    reworded = SELF_TEX.replace(r"\item \label{lem:c1} x", r"\item \label{lem:c1} z")
    expect("reworded", [a.fingerprint == b.fingerprint
                        for a, b in zip(tex_results(reworded), results)],
           [True, True, True, False, True, True, True])
    inserted = SELF_TEX.replace(r"\section{Two}", "\\section{Two}\n\\begin{lemma} new \\end{lemma}")
    moved = tex_results(inserted)
    expect("renumbered", [(r.number, r.fingerprint) for r in moved if r.label == "lem:c"],
           [("2.3", results[3].fingerprint)])
    expect("compare", compare(results, moved),
           ["renumbered Lemma 2.2 -> Lemma 2.3: lem:c",
            "renumbered Lemma 2.1 -> Lemma 2.2: (no label)",
            "renumbered Lemma 2.3 -> Lemma 2.4: (no label)", "added Lemma 2.1: (no label)"])
    plain = SELF_TEX.replace("no label", "no label, reworded")
    expect("compare without labels", compare(results, tex_results(plain)),
           ["reworded Lemma 2.3: (no label)"])
    cases = 9
    print(f"source_table --self-test: {cases - failures}/{cases} cases pass")
    return 1 if failures else 0


def main(argv):
    args = argv[1:]
    if args == ["--self-test"]:
        return self_test()
    if len(args) not in (1, 2) or any(a.startswith("-") for a in args):
        print(__doc__)
        return 2
    try:
        texts = []
        for path in args:
            with open(path, encoding="utf-8") as f:
                texts.append(f.read())
        found = [tex_results(text) for text in texts]
    except (InputError, OSError) as error:
        print(f"source_table: {error}")
        return 2
    if len(args) == 1:
        sys.stdout.write(write_table(args[0], found[0], texts[0]))
    else:
        lines = compare(*found)
        print("\n".join(lines) if lines else "source_table: no numbered result changed")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
