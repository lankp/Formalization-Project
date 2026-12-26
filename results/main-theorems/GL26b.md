# The main theorems of [GL26b] in Lean

E. Guisado Villalgordo, P. Lank, *Remarks on Fourier–Mukai invariances*.  The theorems of the
introduction: the printed statement, the Lean statement of
[`Preprints/Full/GL26b.lean`](../../Preprints/Full/GL26b.lean), and what the words of the Lean
statement mean.  [`README.md`](README.md) explains how a statement is read and the notions that both
theorems use: the site `B` and its base `S`, Noetherian spaces, proper and flat morphisms,
$D^b_{\mathrm{coh}}$, $\Phi_E$, and Fourier–Mukai partners given by `E` (`IsFourierMukaiKernel`).
A number in parentheses is a tag of the Stacks Project; the definition is then AxiomMath's.
Example 1.2 is stated in the same file, in several theorems; it is not repeated here.

The two statements share these variables; `S'` is the $S$ of the preprint:

```lean
variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'}
```

The spaces `Y₁` and `Y₂` are Noetherian because they are proper over the Noetherian `S'`, so this is
not a separate hypothesis.

## Theorem 1.1

> Let $f_i\colon Y_i\to S$ be proper flat morphisms of Noetherian algebraic spaces.  Suppose $Y_1$
> and $Y_2$ are Fourier–Mukai $S$-partners given by a kernel
> $E\in D^b_{\operatorname{coh}}(Y_1\times_S Y_2)$.  Then the following are equivalent:
> (1) $f_1$ is smooth
> (2) $f_2$ is smooth
> (3) $E\in \operatorname{Perf}(Y_1\times_S Y_2)$.

```lean
theorem thm_smoothness (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {E : D B S hS (Limits.pullback f₁ f₂)}
    (hE : FourierMukai.Invariance.IsFourierMukaiKernel f₁ f₂ E) :
    List.TFAE [IsSmoothHom f₁, IsSmoothHom f₂, Perf _ E]
```

All the notions are in [`README.md`](README.md), smooth morphisms (03ZC) and perfect complexes (08G5)
among them.

## Theorem 1.3

> Let $f_i\colon Y_i\to S$ be proper flat morphisms of Noetherian algebraic spaces.  Suppose $Y_1$
> and $Y_2$ are Fourier–Mukai $S$-partners given by a kernel
> $E\in D^b_{\operatorname{coh}}(Y_1\times_S Y_2)$.  Then $f_1$ is Gorenstein if, and only if,
> $f_2$ is Gorenstein.

```lean
theorem thm_gorensteinness (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {E : D B S hS (Limits.pullback f₁ f₂)}
    (hE : FourierMukai.Invariance.IsFourierMukaiKernel f₁ f₂ E) :
    Space.IsGorenstein B S hS f₁.hom ↔ Space.IsGorenstein B S hS f₂.hom
```

| Lean | meaning |
|---|---|
| `f.hom` | `f`, as a morphism of the sheaves that the algebraic spaces are |
| `Space.IsGorenstein B S hS f.hom` | `f` is flat and, on étale charts, the local rings of its fibres are Noetherian and Gorenstein (0E14) |
