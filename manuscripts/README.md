# Manuscripts

The TeX of the preprints the library formalizes, in the authors' current versions (newer than
their arXiv postings); [`FORMALIZATION.md`](../FORMALIZATION.md) says which are formalized and
which are planned.  `sources.toml` names each one (`tex`); `scripts/tags.py` checks the
library's tags against its numbered results, and `scripts/source_table.py <KEY>/main.tex` prints
them (numbers as LaTeX prints them, labels, the labels of items, a fingerprint of each
statement).  The docstring of each paper result quotes its printed statement, and a worker's
brief points to the TeX of its targets.

| paper | files |
|---|---|
| **GL26**: E. Guisado Villalgordo and P. Lank, *Relative Fourier–Mukai theory for algebraic spaces* (arXiv:2609.01298) | `GL26/main.tex`, `GL26/mainbib.bib` |
| **LP26**: P. Lank and B. Pauwels, *Gluing weak approximability along recollements* (arXiv:2610.22161) | `LP26/main.tex`, `LP26/mainbib.bib` |
| **GL26b**: E. Guisado Villalgordo and P. Lank, *Remarks on Fourier–Mukai invariances* (arXiv:2611.21703) | `GL26b/main.tex`, `GL26b/mainbib.bib` |
| **Lan26g**: P. Lank, *Germwise singular Fourier–Mukai partnerships* (arXiv:2610.29944) | `Lan26g/main.tex`, `Lan26g/mainbib.bib` |
| **Lan26k**: P. Lank, *Krull dimension is a Fourier–Mukai invariant* (arXiv:2611.41136) | `Lan26k/main.tex`, `Lan26k/mainbib.bib` |
| **Lan26l**: P. Lank, *Local complete intersections are derived invariant* (arXiv:2612.01393) | `Lan26l/main.tex`, `Lan26l/mainbib.bib` |

The maintainer supplies new versions, and only the orchestrator writes here.  When a version changes,
`scripts/source_table.py OLD.tex NEW.tex` lists the results added, removed, renumbered and
reworded (an older version is `git show <commit>:manuscripts/<KEY>/main.tex`).  A
new preprint gets its directory here and its entry in `sources.toml`.  A point where the Lean
cannot follow the text is put to the maintainer, who may change the manuscript.  LaTeX written
for the papers follows [`LATEX_CONVENTIONS.md`](LATEX_CONVENTIONS.md).
