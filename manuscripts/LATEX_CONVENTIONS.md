# LaTeX conventions

The maintainer's conventions for all LaTeX written for the manuscripts.

## General

- The preamble stays as it is.  No custom macros (`\newcommand`, `\def`) for mathematical notation.
- As little new notation as possible: no "let $E := \ldots$" when the full expression can be written.
- Abstracts in words only, without symbols.
- Indentation by tabs, one for each level, also between new environments and inside BibTeX entries.
- `%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%` above and below `\section`, `\subsection`, `\subsubsection`,
  `\paragraph`, ….

## Displays and diagrams

- `\begin{displaymath} ... \end{displaymath}` for unnumbered displays, not `\[ ... \]` or `$$ ... $$`;
  `\begin{equation} \label{...}` only when the display is referenced.
- Several lines: `aligned` inside `displaymath`, with `&&` for side alignments and `\\&` at the start of each
  new line.  `align*` only for `\intertext` or a footnote.
- Diagrams in plain `tikz-cd`, without the `quiver` package; the preamble defines the styles `curve` and `between`.
- Directly above each `\begin{tikzcd}`, inside the `displaymath` or `equation`, a comment with its q.uiver.app URL.
- The author's options are never normalized: `bend left/right=...`, `curve={height=...}`,
  `shorten <=..., shorten >=...`, `between={...}{...}`.
- The back arrows of a cube are `dashed`, not `crossing over`.

## Symbols

| Write | not |
|---|---|
| `f\colon Y \to X` | `f : Y \longrightarrow X` |
| `\{ p \in \|S\| : \ldots \}` | `\mid`, `\|` as separator |
| `:=` | `\coloneq` |
| `f^\prime`, `f^{\prime\prime}`, `(p^{\prime})^\ast` | `f'`, `f''`, `p^{\prime\ast}` (the swap apostrophe `"label"'` of tikz-cd stays) |
| `\mathbf{L}f^\ast`, `\mathbf{R}f_\ast`, `\beta \ast \alpha` | `^*`, `_*`, `*` |
| `\mathbf{R}(f_i)_\ast` | `\mathbf{R}f_{i\ast}` |
| `\subseteq`, `\not\in`, `\leq`, `\geq`, `\cong` | their variants |
| unit `\eta`, counit `\epsilon` | `\varepsilon` |
| `\oplus` in text, `\bigoplus` in displays | |
| `(` | `\big(` and the like |
| `\operatorname{Hom}`, `D_{\operatorname{qc}}`, `D^b_{\operatorname{coh}}` | other fonts for named operators |
| `\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}` on $D_{\mathrm{qc}}$, `\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}` on $D$ | a macro |
| `\mathbf{L}`, `\mathcal{O}_X`, `\mathfrak{m}` | `\mathbf L`, `\mathcal O`, `\mathfrak m` |
| `X_{\textrm{\'{e}tale}}`, `\textrm{ is an isomorphism}` | other fonts for words in formulas |

## Text

- Simple, plain English, with few semicolons.
- Defined terms in `\textbf{...}`, not `\emph{...}`.
- `\'{e}`, not `é`; quotation marks `` `...' ``, neither Unicode nor `"`.
- A control space after abbreviations: `e.g.\ `, `i.e.\ `, `resp.\ `, `w.r.t.\ `, `loc.\ cit.`
- Numerals of compound terms in formulas: `$2$-category`, `$1$-morphism`, `$(2,1)$-category`.
- "if, and only if,", not "if and only if"; "fibered", not "Cartesian".
- "Let $x$, $y$, and $z$", not "let $x$, let $y$, and let $z$".
- A proof that ends with a diagram ends with "This completes the proof.", without a qed operator.

## References

- `\Cref{...}` for statements, `\eqref{...}` for equations and items, `\Cref{blah}\eqref{blahh}` for Theorem 1(2).
- References from zbMATH; arXiv's BibTeX template for preprints.
- The Stacks Project has the key `StacksProject`:
  `\cite[\href{https://stacks.math.columbia.edu/tag/XXXX}{Tag XXXX}]{StacksProject}`.
- Several of its tags: [Tags ###, ###, and ###], as in
  `\cite[\href{https://stacks.math.columbia.edu/tag/05JV}{Tags 05JV}, \href{https://stacks.math.columbia.edu/tag/056J}{056J}, and \href{https://stacks.math.columbia.edu/tag/01AT}{01AT}]{StacksProject}`.
