#!/usr/bin/env python3
"""The quotations `Source statement: …` of the docstrings against the TeX of the sources.

    scripts/check_quotes.py [--key KEY] [--all] [FILE …]
    scripts/check_quotes.py --self-test

The docstring of a result of a source quotes the printed statement in a paragraph
`Source statement: …` (AGENTS.md, "Sources and Tags").  For each such paragraph of
`library/` and `preprints/` (or of the FILEs) this script finds the
numbered result it quotes and compares the two texts.

**The result.**  The source is the `KEY` of a paragraph `Source statement ([KEY]): …`, or else the
key of the file `preprints/<KEY>.lean`, or of the attribute
`@[paper KEY "label"]` of the declaration; the result is the one with the label of the attribute,
with a label the docstring names in backticks, or with the number the docstring begins with
(`**Remark 8.2**`).  Of several candidates the one closest to the paragraph is taken.  Where no
source with TeX is named, a source that has a passage close to the paragraph is taken.

**The comparison** is made token by token after removing what a docstring writes differently
without changing the text: white space and line breaks, `$`, braces, comments, labels, fonts
(`\\operatorname`, `\\textbf`, …), spacing commands, the environments of displays and
enumerations (an `\\item` is `(1)`, `(2)`, …), and quotation marks.  A `\\cite`, a `\\Cref`, a
reference written out (`Lemma 7.6`, `(2)`) and a text in square brackets outside formulas stand
for each other; the last also stands for an omitted passage, as `…` does.  A footnote may be left
out or written in parentheses.

**The report.**  `CHANGED`: words of the docstring that the source does not have, with those of the
source in their place; `OMITTED`: words of the source missing between quoted ones without a mark.
With `--all` also `PARTIAL`, passages missing at the beginning or the end and whole items, and
`BRACKET`, passages that a text in square brackets replaces.  A paragraph whose result is not found
is `UNLINKED`; those that quote a source without TeX in this repository are only counted.

Exit status: 0 nothing changed, omitted or unlinked; 1 otherwise; 2 usage or input error, or
nothing to compare.
"""
import difflib
import os
import re
import sys
import unicodedata

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # also under `python3 -I`
from source_table import InputError, strip_comment, tex_results
from tags import ROOT, load_sources

FOLDERS = ["library", "preprints"]
REFERRING = {"of", "see", "and", "in", "by"}
OPEN = 6  # what a gap costs in `alignment`
MARK = "⟨ref⟩"  # a reference, or a passage replaced by a text in square brackets

FONTS = ("operatorname|textbf|textit|textrm|textsc|textsf|text|emph|mathbf|mathbb|mathcal|mathrm|"
         "mathit|mathsf|boldsymbol|mathrlap|mathllap|mbox")
DROPPED = (r"\\(?:hfill|quad|qquad|left|right|bigl|bigr|big|Big|limits|nolimits|displaystyle|"
           r"noindent|par|medskip|smallskip|centering|intertext|nonumber|gathered|aligned)\b")
ENVIRONMENTS = r"\\(?:begin|end)\{(?:displaymath|equation\*?|align\*?|gathered|aligned|center)\}"

REFERENCE = (r"\(?(?:Lemma-Definition|Example-Claim|Theorem|Lemma|Proposition|Corollary|Remark|"
             r"Example|Definition|Setup|Notation|Question|Section|Appendix)s?[\s~]+"
             r"(?:[0-9A-Z]+\.)?[0-9]+(?:\s?\([0-9a-z]+\))?\)?"
             r"(?:,? (?:and )?[0-9A-Z]+\.[0-9]+(?:\s?\([0-9a-z]+\))?)*"
             r"|\(?`?(?:diag|eq|lem|thm|prop|cor|def|setup):[^\s()`]*`?\)?"
             r"|(?:Tags?|Stacks) [0-9][0-9A-Z]{3}(?:,? (?:and )?[0-9][0-9A-Z]{3})*")
ACCENTS = {"'": "\u0301", "`": "\u0300", '"': "\u0308", "^": "\u0302"}
ROMAN = ["", "i", "ii", "iii", "iv", "v", "vi", "vii", "viii", "ix", "x"]
UNICODE = {"⟶": "\\rightarrow", "→": "\\rightarrow", "≅": "\\cong", "⊗": "\\otimes",
           "×": "\\times", "∈": "\\in", "≤": "\\le", "≥": "\\ge", "⊆": "\\subseteq",
           "∘": "\\circ", "∩": "\\cap", "𝒪": "O", "𝐑": "R", "𝐋": "L", "ℤ": "Z", "𝓗om": "H om",
           "ᴸ": "^ L", "Φ": "\\Phi", "σ": "\\sigma", "η": "\\eta", "ε": "\\epsilon",
           "α": "\\alpha", "β": "\\beta", "φ": "\\varphi", "λ": "\\lambda", "θ": "\\theta",
           "χ": "\\chi", "ξ": "\\xi", "ρ": "\\rho", "ω": "\\omega", "μ": "\\mu", "Δ": "\\Delta",
           "₁": "_ 1", "₂": "_ 2", "₃": "_ 3", "⋆": "\\star", "ᵢ": "_ i"}


class Bracket(str):
    """`MARK` where the docstring has a text in square brackets."""


def braced(text, i):
    """The end of the group that opens at `text[i] == "{"`."""
    depth = 0
    for j in range(i, len(text)):
        depth += {"{": 1, "}": -1}.get(text[j], 0) if text[j - 1:j] != "\\" else 0
        if depth == 0:
            return j + 1
    return len(text)


def number_items(text):
    """`\\item` as `(1)`, `(2)`, … in each enumeration, `\\setcounter{enumi}` respected."""
    out, stack, last = [], [], 0
    token = re.compile(r"\\begin\{(?:enumerate|itemize)\}|\\end\{(?:enumerate|itemize)\}"
                       r"|\\setcounter\{enumi+\}\{(\d+)\}|\\item\b(?:\[[^\]]*\])?")
    for m in token.finditer(text):
        out.append(text[last:m.start()])
        start = last = m.end()
        word = m.group(0)
        if word.startswith("\\begin"):
            stack.append([0, "\\arabic" if not stack else "\\alph"])
            if text[last:].lstrip().startswith("["):
                i, depth = text.index("[", last), 0
                for j in range(i, len(text)):
                    depth += {"[": 1, "]": -1, "{": 1, "}": -1}.get(text[j], 0)
                    if depth == 0:
                        last = j + 1
                        break
                style = re.search(r"\\(?:arabic|roman|alph)", text[start:last])
                stack[-1][1] = style.group(0) if style else stack[-1][1]
        elif word.startswith("\\end"):
            if stack:
                stack.pop()
        elif word.startswith("\\setcounter"):
            if stack:
                stack[-1][0] = int(m.group(1))
        elif stack:
            stack[-1][0] += 1
            n, style = stack[-1]
            name = {"\\alph": chr(96 + n), "\\roman": ROMAN[n % len(ROMAN)]}.get(style, n)
            out.append(f" ({name}) ")
    return "".join(out) + text[last:]


def tokens(text, docstring, footnotes=False, items=None):
    """The words and symbols of a TeX text, without what a docstring may write differently; with
    `footnotes`, a footnote is a text in parentheses, and else it is left out.  `items` maps the
    labels of items to their numbers `(k)`, which `\\ref` and `\\eqref` print."""
    text = "\n".join(strip_comment(line) for line in text.split("\n"))
    text = re.sub(r"\\begin\{tikzcd\}.*?\\end\{tikzcd\}", f" {MARK} ", text, flags=re.S)
    text = re.sub(r"\\label(?:\[[^\]]*\])?\{[^}]*\}", " ", text)
    text = number_items(text)
    text = re.sub(r"\\footnote(?:mark|text)?\{", lambda m: "\\footnote{", text)
    while "\\footnote{" in text:
        i = text.index("\\footnote{")
        stop = braced(text, i + len("\\footnote"))
        note = f" ({text[i + len('\\footnote') + 1:stop - 1]}) " if footnotes else " "
        text = text[:i] + note + text[stop:]
    text = re.sub(r"\\(?:cite[a-z]*|footref|href)\s*(?:\[(?:[^\[\]{}]|\{(?:[^{}]|\{[^{}]*\})*\})*\]"
                  r")*\s*\{[^{}]*\}", f" {MARK} ", text)
    text = re.sub(r"\\(?:ref|eqref)\{([^{}]*)\}",
                  lambda m: f" {(items or {}).get(m.group(1), MARK)} ", text)
    text = re.sub(r"\\(?:[cC]ref|ref|eqref|autoref)\{[^{}]*\}", f" {MARK} ", text)
    if docstring:
        text = brackets(" ".join(text.split()))
        text = re.sub(REFERENCE, f" {MARK} ", text.replace("…", " ⟨B⟩ ").replace("...", " ⟨B⟩ "))
    text = re.sub(r"\\(['`\"^])(?:\{([A-Za-z])\}|([A-Za-z]))", lambda m: unicodedata.normalize(
        "NFC", (m.group(2) or m.group(3)) + ACCENTS[m.group(1)]), text)
    text = re.sub(ENVIRONMENTS, " ", text)
    text = text.replace("\\{", " ⦃ ").replace("\\}", " ⦄ ")
    text = re.sub(r"\\mathbb\s*(?:\{R\}|R(?![A-Za-z]))", " ℝ ", text)  # not the `R` of `R f_*`
    text = re.sub(rf"\\(?:{FONTS})\s*(?:\{{([A-Za-z])\}}|\s([A-Za-z])(?=[A-Za-z]))",
                  lambda m: f" {m.group(1) or m.group(2)} ", text)
    text = re.sub(rf"\\(?:{FONTS})(?![A-Za-z])", " ", text)
    text = re.sub(r"(?<![A-Za-z\\])([LR])([a-zA-Z])(?=[_^\\₁₂₃])", r" \1 \2", text)
    text = re.sub(DROPPED, " ", text)
    text = re.sub(r"\\[,;:!\s]|\\\\(?:\[[^\]]*\])?|~|&|\$", " ", text)
    for old, new in (("\\colon", ":"), ("\\lbrace", "\\{"), ("---", "—"), ("--", "–"),
                     ("''", " "), ("``", " "),
                     ("\\geq", "\\ge"), ("\\leq", "\\le"), ("\\to", "\\rightarrow"),
                     ("^\\prime", "'"), ("^{\\prime\\prime}", "''"), ("^{\\prime}", "'"),
                     ("\\ast", "*"), ("\\dots", "\\ldots")):
        text = text.replace(old, new + (" " if new[-1:].isalpha() and new[0] == "\\" else ""))
    text = re.sub(r"\\R(?![A-Za-z])", "R", text)
    if docstring:
        for old, new in UNICODE.items():
            text = text.replace(old, f" {new} ")
    text = re.sub(r"[{}`\"“”‘]", " ", text)
    text = re.sub(rf"{MARK}(?:(?:\s|,|and\b)*{MARK})+", MARK, text)  # several references as one
    found = re.findall(rf"{re.escape(MARK)}|⟨B⟩|\\[A-Za-z]+|\\.|[^\W_]+|\S", text)
    return [Bracket(MARK) if t == "⟨B⟩" else t for t in found if t != "’"]


def brackets(text):
    """The texts in square brackets outside formulas, as `MARK`."""
    out, i, math = [], 0, False
    while i < len(text):
        if text[i] == "$" and text[i - 1:i] != "\\":
            math = not math
        if text[i] == "[" and not math:
            depth = 0
            for j in range(i, len(text)):
                depth += {"[": 1, "]": -1}.get(text[j], 0)
                if depth == 0:
                    break
            inside = text[i + 1:j]
            words = re.search(r"[A-Za-z.]{2}|…|.{7}|^\(\w+\)$", inside, re.S)
            if words and "\\arrow" not in inside:
                out.append(" ⟨B⟩ ")
                i = j + 1
                continue
        out.append(text[i])
        i += 1
    return "".join(out)


def quotations(text):
    """The quotations of a Lean file: line, the docstring, what follows it, the source `KEY` of
    `Source statement ([KEY]): …`, and the paragraph."""
    for m in re.finditer(r"/--.*?-/|/-!.*?-/", text, re.S):
        doc = m.group(0)[3:-2]
        for q in re.finditer(r"^Source statement([^:\n]{0,40}):\s*", doc, re.M):
            source = re.search(r"\[(\w+)", q.group(1))
            rest = doc[q.end():]
            stop = re.search(r"\n\s*\n", rest)
            if rest.startswith('"'):  # up to the closing quotation mark
                rest = rest[1:]
                stop = re.search(r'(?<!\\)"', rest) or stop
            line = text.count("\n", 0, m.start() + 3 + q.start()) + 1
            yield (line, doc, text[m.end():m.end() + 1500], source.group(1) if source else None,
                   rest[:stop.start()] if stop else rest)


def candidates(path, doc, after, source, sources):
    """The keys, labels and numbers a docstring and its declaration name."""
    head = re.match(r"\s*((?:@\[.*?\]\s*|set_option[^\n]*\n\s*|omit[^\n]*\n\s*)*)", after, re.S)
    tags = re.findall(r'paper ([A-Za-z0-9]+) "([^"]*)"', head.group(1))
    m = re.search(r"preprints/(?:\w+/)?(\w+)\.lean$", path)
    keys = [source] if source else [m.group(1)] if m else [k for k, _ in tags]
    if not keys:
        keys = [k for k in sources if re.search(rf"\b{k}\b", doc)]
    labels = [label for _, label in tags]
    labels += re.findall(r"`([A-Za-z_]+:[^`\s]+)`", doc.split("Source statement")[0])
    numbers = re.findall(r"(?:Theorem|Lemma|Proposition|Corollary|Remark|Example|Definition|"
                         r"Definition|Question|Notation|Setup)s? ([0-9A-Z]+\.[0-9]+)",
                         doc.split("Source statement")[0])
    return list(dict.fromkeys(keys)), labels, numbers


def words_of(tokens_):
    """The tokens other than punctuation and references."""
    return [t for t in tokens_ if t != MARK and t not in ".,:;()’'"]


def same_reference(mine, theirs):
    """Does the docstring write out, or leave out, a reference of the source?"""
    return (MARK in theirs or MARK in mine) and set(words_of(theirs)) <= REFERRING and all(
        re.fullmatch(r"[0-9][0-9A-Z]*|[A-Z]|-|\[|\]", t) or t in REFERRING
        for t in words_of(mine))


def is_item(printed, c, d):
    """Is `printed[c:d]` made of whole items of an enumeration, or the number of one?"""
    def number(i):
        return (i + 2 < len(printed) and printed[i] == "(" and printed[i + 2] == ")"
                and re.fullmatch(r"\d+|[a-z]|[ivx]+", printed[i + 1]))
    def whole(c, d):
        return bool(number(c)) and (d == c + 3 or d == len(printed) or bool(number(d)))
    if whole(c, d):
        return True
    left, right = (c, d), (c, d)  # the same words may be cut out further left or right
    while left[0] > 0 and printed[left[0] - 1] == printed[left[1] - 1]:
        left = left[0] - 1, left[1] - 1
        if whole(*left):
            return True
    while right[1] < len(printed) and printed[right[0]] == printed[right[1]]:
        right = right[0] + 1, right[1] + 1
        if whole(*right):
            return True
    return False


def alignment(quoted, printed):
    """The opcodes, as those of `difflib`, of the alignment with many equal tokens and few gaps:
    an equal token counts 2, a gap -OPEN and each token of the docstring in it -1; what the source
    has before and after the quotation costs nothing."""
    size = len(quoted)
    for i in range(len(printed) - size + 1):
        if printed[i:i + size] == quoted:  # also where the source begins with its first words
            return [("insert", 0, 0, 0, i), ("equal", 0, size, i, i + size),
                    ("insert", size, size, i + size, len(printed))]
    first = 0
    while first < min(len(quoted), len(printed)) and quoted[first] == printed[first]:
        first += 1
    a, b = quoted[first:], printed[first:]
    low = float("-inf")
    n, m = len(a), len(b)
    # `equal[j]`: the best score of `a[:i]`, `b[:j]` ending in an equal pair; `gap[j]`: in a gap
    equal, gap = [0] + [low] * m, [low] + [-OPEN if first else 0] * m
    back_equal, back_gap = [], [[(0, "e" if j == 1 else "g") for j in range(m + 1)]]
    for i in range(1, n + 1):
        new_equal, new_gap = [low] * (m + 1), [low] * (m + 1)
        come, go = [None] * (m + 1), [None] * (m + 1)
        new_gap[0], go[0] = max((equal[0] - OPEN - 1, "e"), (gap[0] - 1, "g"))
        go[0] = (1, go[0])
        x = a[i - 1]
        for j in range(1, m + 1):
            if x == b[j - 1]:
                e, g = equal[j - 1], gap[j - 1]
                new_equal[j], come[j] = (e + 2, "e") if e >= g else (g + 2, "g")
            new_gap[j], go[j] = max((equal[j] - OPEN - 1, (1, "e")), (gap[j] - 1, (1, "g")),
                                    (new_equal[j - 1] - OPEN, (0, "e")), (new_gap[j - 1], (0, "g")))
        equal, gap = new_equal, new_gap
        back_equal.append(come)
        back_gap.append(go)
    _, j, state = max(max((equal[j], j, "e"), (gap[j], j, "g")) for j in range(m + 1))
    pairs, i = [], n
    while i > 0 or j > 0:
        if state == "e":
            if i == 0 or j == 0:
                break
            pairs.append((i - 1 + first, j - 1 + first))
            state = back_equal[i - 1][j]
            i, j = i - 1, j - 1
        else:
            step, state = back_gap[i][j]
            i, j = (i - 1, j) if step else (i, j - 1)
    pairs = [(k, k) for k in range(first)] + pairs[::-1]
    ops, i, j = [], 0, 0
    for p, q in [*pairs, (len(quoted), len(printed))]:
        if p > i or q > j:
            ops.append(("replace", i, p, j, q))
        if p < len(quoted):
            ops.append(("equal", p, p + 1, q, q + 1))
        i, j = p + 1, q + 1
    return ops


def differences(quoted, printed):
    """`(class, words of the docstring, words of the source, context)` for each difference."""
    out = []
    ops = alignment(quoted, printed)
    for op, a, b, c, d in ops:
        if op == "equal":
            continue
        mine, theirs = quoted[a:b], printed[c:d]
        if [t for t in mine if t != MARK] == [t for t in theirs if t != MARK]:
            continue
        if not words_of(mine + theirs) or same_reference(mine, theirs):
            continue
        beside = quoted[max(0, a - 1):b + 1]
        if not words_of(mine):
            if any(isinstance(t, Bracket) for t in beside):
                kind = "BRACKET"
            elif not words_of(quoted[:a]) or not words_of(quoted[b:]):
                kind = "PARTIAL"
            elif is_item(printed, c, d):
                kind = "PARTIAL"
            else:
                kind = "OMITTED"
        else:
            kind = "CHANGED"
        out.append((kind, mine, theirs, quoted[max(0, a - 6):a]))
    return out


def problems_of(found):
    """The number of the differences that are reported by default."""
    return sum(kind in ("CHANGED", "OMITTED") for kind, *_ in found)


def segments(words):
    """The parts of a quotation between its texts in square brackets."""
    parts = [[]]
    for word in words:
        if isinstance(word, Bracket):
            parts.append([])
        else:
            parts[-1].append(word)
    return [part for part in parts if words_of(part)]


def by_segments(words, text, whole):
    """The differences of the parts of a quotation, each with the result or, when that is closer,
    with the passage of the source that is closest to it."""
    out = []
    for part in segments(words):
        found = differences(part, text)
        if problems_of(found):
            other = passage(part, whole)
            if other:
                found = min(found, differences(part, other), key=problems_of)
        out += found
    return out


def link(path, doc, after, source, words, sources, printed):
    """The result a quotation quotes: `(key, result)`, or `None`."""
    keys, labels, numbers = candidates(path, doc, after, source, sources)
    best = None
    for key in keys:
        for r, text in printed.get(key, []):
            exact = r.label in labels or any(label in labels for label in r.items)
            if not exact and r.number not in numbers:
                continue
            rank = (closeness(words, text) + (0.2 if exact else 0), -len(text))
            if best is None or rank > best[0]:
                best = (rank, key, r, text)
    return best[1:] if best else None


def passage(words, text):
    """The passage of the tokens `text` of a whole source that quotes `words`, or `None`."""
    size = 4
    grams = {}
    for i in range(len(text) - size + 1):
        grams.setdefault(tuple(text[i:i + size]), []).append(i)
    starts = [i - n for n in range(len(words) - size + 1)
              for i in grams.get(tuple(words[n:n + size]), ())]
    if not starts:
        return None
    width = 40 + len(words) // 4
    votes = {}
    for start in starts:
        votes[start // width] = votes.get(start // width, 0) + 1
    found = [text[max(0, block * width - width):(block + 2) * width + len(words)]
             for block in sorted(votes, key=votes.get, reverse=True)[:8]]
    return max(found, key=lambda part: closeness(words, part))


def closeness(words, text):
    """The proportion of `words` that `text` has in the same order."""
    blocks = difflib.SequenceMatcher(None, words, text, autojunk=False).get_matching_blocks()
    return sum(m.size for m in blocks) / max(1, len(words))


def source_of(paragraph, printed):
    """The key of the source that has a passage close to a paragraph, or `None`: at least nine
    tenths of the tokens in common, or three quarters with twelve consecutive ones."""
    best = (0.75, None)
    for key, results in printed.items():
        words = tokens(paragraph, True, items=results.items)
        text = passage(words, results.whole) if len(words_of(words)) >= 8 else None
        run = text and difflib.SequenceMatcher(None, words, text, autojunk=False
                                               ).find_longest_match().size
        near = closeness(words, text) if text else 0
        if run and (run >= 12 or near >= 0.9):
            best = max(best, (near, key), key=lambda pair: pair[0])
    return best[1]


def report(path, text, sources, printed, everything, only=None):
    """The lines of the report on one file, and the numbers of its quotations compared, of
    problems, and of the quotations not compared.  With `only`, a key, those of that source."""
    lines, count, problems, others = [], 0, 0, 0
    for line, doc, after, source, paragraph in quotations(text):
        keys = [k for k in candidates(path, doc, after, source, sources)[0] if k in printed]
        if not keys and source is None:
            keys = [k for k in [source_of(paragraph, printed)] if k]
        if not keys:
            others += 1  # a source whose TeX is not here
            continue
        if only is not None and only not in keys:
            continue
        words = tokens(paragraph, True, items=printed[keys[0]].items)
        found = link(path, doc, after, source, words, sources, printed)
        near = closeness(words, found[2]) if found else 0
        if near < 0.8:  # a passage of a proof or of the running text
            for key in keys:
                text_ = passage(words, printed[key].whole)
                if text_ and closeness(words, text_) > max(near + 0.05, 0.5):
                    near = closeness(words, text_)
                    found = key, None, text_
        if found and only is not None and found[0] != only:
            continue
        count += 1
        if found is None:
            lines.append(f"{path}:{line}: UNLINKED: {' '.join(words[:12])}")
            problems += 1
            continue
        key, result, tex = found
        found_ = []
        for text_ in [tex, *(printed[key].variants[result.name()] if result else [])]:
            found_.append(differences(words, text_))
            if not problems_of(found_[-1]):
                break
            found_.append(by_segments(words, text_, printed[key].whole))
        for kind, mine, theirs, before in min(found_, key=problems_of):
            if kind in ("CHANGED", "OMITTED"):
                problems += 1
            elif not everything:
                continue
            name = result.name() if result else "running text"
            lines.append(f"{path}:{line}: [{key}] {name}: {kind} after "
                         f"«{' '.join(before)}»: docstring «{' '.join(mine)}», "
                         f"source «{' '.join(theirs)}»")
    return lines, count, problems, others


def read_sources():
    """The registry, and for each source with TeX here its results with the words of each."""
    with open(os.path.join(ROOT, "sources.toml"), encoding="utf-8") as f:
        sources = load_sources(f.read())
    printed = {}
    for key, source in sources.items():
        if "tex" in source:
            with open(os.path.join(ROOT, source["tex"]), encoding="utf-8") as f:
                printed[key] = results_of(f.read())
    return sources, printed


class Printed(list):
    """The numbered results of a source, each with the tokens of its statement; `whole` has the
    tokens of the whole text, `variants` those of each result with its footnotes, and
    with references to items as references; `items` maps the labels of items to their numbers."""


def results_of(text):
    """The numbered results of a TeX text, as `Printed`."""
    plain = "\n".join(strip_comment(line) for line in text.split("\n"))
    out = Printed()
    found = tex_results(text)
    out.items = {label: number for r in found for label, number in r.items.items()}
    out.whole, out.variants = tokens(plain, False, items=out.items), {}
    for r in found:
        body = plain[r.start:r.stop] if r.stop is not None else ""
        title = re.match(r"\s*\[", body)
        if title:  # the optional title of the environment
            depth = 0
            for j, char in enumerate(body):
                depth += {"[": 1, "]": -1, "{": 1, "}": -1}.get(char, 0)
                if depth == 0 and char == "]":
                    body = body[j + 1:]
                    break
        out.append((r, tokens(body, False, items=out.items)))
        out.variants[r.name()] = [tokens(body, False, footnotes=True, items=out.items),
                                  tokens(body, False)]
    return out


SELF_TEX = r"""
\newtheorem{theorem}{Theorem}[section]
\newtheorem{remark}[theorem]{Remark}
\section{One}
\begin{theorem}[{\cite[Lemma 1]{A:2}}]
  \label{thm:a}
  Let $f\colon Y\to X$ be \textbf{proper}, see \cite[\href{https://x}{Tag 1}]{B}. % comment
  \begin{enumerate}[label=(\arabic*)]
    \item\label[theorem]{thm:a1} $E\in D_{\operatorname{qc}}(X)$ is zero
    \item $f^\prime$ is flat.
  \end{enumerate}
\end{theorem}
\begin{remark} No label here. \end{remark}
\begin{remark} Let $f$ be flat and $h$ smooth and proper. Let $g$ be flat. \end{remark}
"""


def self_test():
    failures = cases = 0
    printed = {"K1": results_of(SELF_TEX)}

    def expect(name, statement, want, head='**Theorem 1.1** (`thm:a`).',
               attribute='@[paper K1 "thm:a"]'):
        nonlocal failures, cases
        cases += 1
        text = f"/-- {head}\n\nSource statement: {statement} -/\n{attribute}\ntheorem x : True"
        lines, *_ = report("F.lean", text, {"K1": {}}, printed, True)
        got = [re.search(r"CHANGED|OMITTED|PARTIAL|BRACKET|UNLINKED", line).group(0)
               for line in lines]
        if got != want:
            failures += 1
            print(f"FAIL {name}: {lines}")

    whole = ("Let $f\\colon Y \\to X$ be\nproper, see [B, Tag 1]. (1) $E \\in D_{qc}(X)$ is zero "
             "(2) $f'$ is flat.")
    expect("the same text", whole, [])
    expect("in quotation marks", f'"{whole}"', [])
    expect("a changed word", whole.replace("zero", "bounded"), ["CHANGED"])
    expect("an added word", whole.replace("is zero", "is always zero"), ["CHANGED"])
    expect("a word left out", whole.replace("be\nproper", "proper"), ["OMITTED"])
    expect("a marked omission", whole.replace("(1) $E \\in D_{qc}(X)$ is zero", "[…]"),
           ["BRACKET"])
    expect("one item", "$E\\in D_{\\operatorname{qc}}(X)$ is zero", ["PARTIAL", "PARTIAL"])
    expect("one item, with the first word of the source", "Let $g$ be flat.", ["PARTIAL"],
           "**Remark 1.3** of [K1].", "")
    expect("by number", "No label here.", [], "**Remark 1.2** of [K1].", "")
    expect("by the label of an item", whole, [], "x", '@[paper K1 "thm:a1"]')
    expect("no result", "The sum of two odd numbers is even.", ["UNLINKED"], "[K1]", "")
    expect("no key, a passage of a source here", whole.replace("zero", "bounded"),
           ["PARTIAL", "CHANGED", "PARTIAL"], "x", "")
    expect("a source without TeX", "Every finite abelian group is a direct sum of cyclic groups.",
           [], "x", "")
    print(f"check_quotes --self-test: {cases - failures}/{cases} cases pass")
    return 1 if failures else 0


def main(argv):
    args = argv[1:]
    if args == ["--self-test"]:
        return self_test()
    everything = "--all" in args
    args = [a for a in args if a != "--all"]
    key = None
    if "--key" in args[:-1]:
        i = args.index("--key")
        key, args = args[i + 1], args[:i] + args[i + 2:]
    if any(a.startswith("-") for a in args):
        print(__doc__)
        return 2
    try:
        sources, printed = read_sources()
    except (InputError, OSError) as error:
        print(f"check_quotes: {error}")
        return 2
    if key is not None and key not in printed:
        print(f"check_quotes: no TeX of `{key}` in sources.toml")
        return 2
    paths = args or sorted(
        os.path.relpath(os.path.join(folder, name), ROOT)
        for top in FOLDERS for folder, _, names in os.walk(os.path.join(ROOT, top))
        for name in names if name.endswith(".lean"))
    count = problems = others = 0
    for path in paths:
        with open(os.path.join(ROOT, path), encoding="utf-8") as f:
            text = f.read()
        if "Source statement" not in text:
            continue
        lines, n, bad, rest = report(path, text, sources, printed, everything, key)
        count, problems, others = count + n, problems + bad, others + rest
        for line in lines:
            print(line)
    print(f"check_quotes: {count} quotations compared, {problems} difference(s); "
          f"{others} of sources without TeX here not compared")
    if count == 0:
        print("check_quotes: nothing to compare")
        return 2
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
