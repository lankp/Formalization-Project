# [Lan26k], *Krull dimension is a Fourier–Mukai invariant*: the results of the introduction

For the theorem and the corollaries of Section 1: the printed statement, the Lean statement as it
stands in `Preprints/Full/Lan26k.lean`, and what its hypotheses and notions mean.  The
[first page](README.md) of this folder says how such a statement is read, and explains the notions that
all preprints share, Fourier–Mukai partners (`IsFourierMukaiKernel`) among them.  The printed $S$ of
Corollary 1.4 is $S'$.

## Dimension and depth

* `dimension B S hS X.1 X.2`: $\dim X$ (Tag 04N6), the supremum of the dimensions $\dim_x(X)$ of
  $X$ at its points (Tag 04N5).  The empty space has dimension $-\infty$.
* `localRingDepth B S hS x`: $\operatorname{depth}_x(X)$, the least depth (Tag 00LI) of $\mathcal O_{U,u}$ for
  the étale morphisms $U\to X$ from a scheme and the points $u$ over $x$; for $X$ locally Noetherian all
  these depths agree.
* `IsCohenMacaulay X`: $\operatorname{depth}_x(X)$ is the dimension of the local ring of $X$ at $x$
  for every $x\in|X|$.  This dimension (Tag 04NA) is likewise the least $\dim\mathcal O_{U,u}$, and all
  these dimensions agree.
* `IsEquidimensional X`: $\dim_x(X)=\dim X$ for every $x\in|X|$.

## Theorem 1.2 (`introthm:main`)

> Let $Y_1$ and $Y_2$ be proper algebraic spaces over a field $k$ which are Fourier–Mukai partners.
> Then $\dim Y_1=\dim Y_2$.  Moreover, there exists a bijection between the connected components of
> $|Y_1|$ and $|Y_2|$ such that corresponding components are Fourier–Mukai partners, have the same Krull
> dimension, and have the same set of depths at closed points.  Furthermore, $Y_1$ is Cohen–Macaulay
> if, and only if, $Y_2$ is Cohen–Macaulay.  In fact, the same holds for being Cohen–Macaulay and
> equidimensional.

```lean
variable {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S}
  {Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ FourierMukai.AlgebraicSpace.fieldSpace hS hk σ}
  {f₂ : Y₂ ⟶ FourierMukai.AlgebraicSpace.fieldSpace hS hk σ}
```

```lean
theorem introthm_main (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)} (hE : IsFourierMukaiKernel f₁ f₂ E) :
    dimension B S hS Y₁.1 Y₁.2 = dimension B S hS Y₂.1 Y₂.2 ∧
    (∃ e : ConnectedComponents (Pts Y₁) ≃ ConnectedComponents (Pts Y₂),
      ∀ (c : ConnectedComponents (Pts Y₁)) {C₁ C₂ : AlgebraicSpaces B S hS} (j₁ : C₁ ⟶ Y₁)
        (j₂ : C₂ ⟶ Y₂), IsOpenImmersion B S hS j₁.hom → IsOpenImmersion B S hS j₂.hom →
        Set.range (ptsMap j₁) = ConnectedComponents.mk ⁻¹' {c} →
        Set.range (ptsMap j₂) = ConnectedComponents.mk ⁻¹' {e c} →
        (∃ F, IsFourierMukaiKernel (j₁ ≫ f₁) (j₂ ≫ f₂) F) ∧
        dimension B S hS C₁.1 C₁.2 = dimension B S hS C₂.1 C₂.2 ∧
        {d | ∃ x : Pts C₁, IsClosedPt x ∧ AlgebraicGeometry.Space.localRingDepth B S hS x = d} =
          {d | ∃ x : Pts C₂, IsClosedPt x ∧ AlgebraicGeometry.Space.localRingDepth B S hS x = d}) ∧
    (FourierMukai.AlgebraicSpace.IsCohenMacaulay Y₁ ↔ FourierMukai.AlgebraicSpace.IsCohenMacaulay
      Y₂) ∧
    ((FourierMukai.AlgebraicSpace.IsCohenMacaulay Y₁ ∧ IsEquidimensional Y₁) ↔
      (FourierMukai.AlgebraicSpace.IsCohenMacaulay Y₂ ∧ IsEquidimensional Y₂))
```

* `f₁`, `f₂`, `hf₁`, `hf₂`: the structure morphisms $Y_i\to\operatorname{Spec}(k)$, which are proper.
* `hE`: $Y_1$ and $Y_2$ are Fourier–Mukai partners, by the kernel `E`.
* `e`: the bijection between the sets of connected components of $|Y_1|$ and $|Y_2|$.
* `j₁`, `j₂`: the component $c$ of $|Y_1|$ and the component $e(c)$ of $|Y_2|$ as open subspaces, that
  is, open immersions $C_i\to Y_i$ with image $c$ and $e(c)$.  The claims hold for all such $C_i$.
  Such $C_i$ exist and are unique up to isomorphism: the components are open (Lemma 6.9 (1)), and every open subset of $|Y_i|$ is the
  set of points of an open subspace (Tag 03BZ, AxiomMath's `openSubspaceOfPoints`).
* The three claims on them: $C_1$ and $C_2$ are Fourier–Mukai partners over $k$, by some kernel `F`;
  $\dim C_1=\dim C_2$; and the sets of the numbers $\operatorname{depth}_x(C_i)$, for the closed points
  $x$ of $C_i$, are equal.
* The last two lines are the two claims on Cohen–Macaulay spaces.

## Corollary 1.3 (`cor:intro_projective`)

> Let $Y_1$ and $Y_2$ be projective schemes over a field $k$.  Suppose there exists an exact $k$-linear
> equivalence $D^b_{\operatorname{coh}}(Y_1)\to D^b_{\operatorname{coh}}(Y_2)$.  Then the conclusions of
> Theorem 1.2 hold for $Y_1$ and $Y_2$.  In particular, $\dim Y_1=\dim Y_2$.

```lean
theorem cor_intro_projective {X₁ X₂ : BigFppfOver B S hS}
    (p₁ : X₁ ⟶ FourierMukai.AlgebraicSpace.fieldObject hS hk σ)
    (p₂ : X₂ ⟶ FourierMukai.AlgebraicSpace.fieldObject hS hk σ)
    (hp₁ : IsProjective ((BigFppfOver.toScheme B S hS).map p₁))
    (hp₂ : IsProjective ((BigFppfOver.toScheme B S hS).map p₂))
    (Φ : BoundedCoherentDerived ((BigFppfOver.toScheme B S hS).obj X₁) ⥤
      BoundedCoherentDerived ((BigFppfOver.toScheme B S hS).obj X₂))
    [Φ.CommShift ℤ] [Φ.IsTriangulated] [Φ.IsEquivalence]
    (hΦ : letI := modulesLinearOverField k ((BigFppfOver.toScheme B S hS).map p₁)
      letI := modulesLinearOverField k ((BigFppfOver.toScheme B S hS).map p₂)
      Φ.Linear k) :
    dimension B S hS (schemeSpace X₁).1 (schemeSpace X₁).2 =
      dimension B S hS (schemeSpace X₂).1 (schemeSpace X₂).2 ∧
    (∃ e : ConnectedComponents (Pts (schemeSpace X₁)) ≃ ConnectedComponents (Pts (schemeSpace X₂)),
      ∀ (c : ConnectedComponents (Pts (schemeSpace X₁))) {C₁ C₂ : AlgebraicSpaces B S hS}
        (j₁ : C₁ ⟶ schemeSpace X₁) (j₂ : C₂ ⟶ schemeSpace X₂),
        IsOpenImmersion B S hS j₁.hom → IsOpenImmersion B S hS j₂.hom →
        Set.range (ptsMap j₁) = ConnectedComponents.mk ⁻¹' {c} →
        Set.range (ptsMap j₂) = ConnectedComponents.mk ⁻¹' {e c} →
        (∃ F, IsFourierMukaiKernel (j₁ ≫ schemeSpaceMap p₁) (j₂ ≫ schemeSpaceMap p₂) F) ∧
        dimension B S hS C₁.1 C₁.2 = dimension B S hS C₂.1 C₂.2 ∧
        {d | ∃ x : Pts C₁, IsClosedPt x ∧ AlgebraicGeometry.Space.localRingDepth B S hS x = d} =
          {d | ∃ x : Pts C₂, IsClosedPt x ∧ AlgebraicGeometry.Space.localRingDepth B S hS x = d}) ∧
    (FourierMukai.AlgebraicSpace.IsCohenMacaulay (schemeSpace X₁) ↔
      FourierMukai.AlgebraicSpace.IsCohenMacaulay (schemeSpace X₂)) ∧
    ((FourierMukai.AlgebraicSpace.IsCohenMacaulay (schemeSpace X₁) ∧ IsEquidimensional
      (schemeSpace X₁)) ↔
      (FourierMukai.AlgebraicSpace.IsCohenMacaulay (schemeSpace X₂) ∧ IsEquidimensional
        (schemeSpace X₂)))
```

* `X₁`, `X₂`, `p₁`, `p₂`, `hp₁`, `hp₂`: the printed schemes $Y_1$, $Y_2$ with their structure morphisms
  to $\operatorname{Spec}(k)$, which are projective: $Y_i$ is closed
  in $\mathbf P(\mathcal E)$ for a quasi-coherent module $\mathcal E$ of finite type on
  $\operatorname{Spec}(k)$ (Tag 01W8), that is, in some $\mathbf P^n_k$.  `fieldObject hS hk σ` is
  $\operatorname{Spec}(k)$ as an object of the site.
* `Φ`, with `CommShift`, `IsTriangulated`, `IsEquivalence`, and `hΦ`: an exact equivalence that is
  $k$-linear for the $k$-linear structures given by `p₁` and `p₂`.
* The conclusions are those of Theorem 1.2, for the algebraic spaces `schemeSpace X₁` and
  `schemeSpace X₂`, the schemes regarded as algebraic spaces; `schemeSpaceMap pᵢ` is $p_i$ as a
  morphism of algebraic spaces.

## Corollary 1.4 (`cor:intro_relative`)

> Let $S$ be a Noetherian algebraic space and $d\geq0$.  Suppose $f_i\colon Y_i\to S$ are proper flat
> morphisms of algebraic spaces.  Assume that $Y_1$ and $Y_2$ are Fourier–Mukai $S$-partners.  For every
> $s\in|S|$, write $(Y_i)_s=Y_i\times_S\operatorname{Spec}(\kappa(s))$.
> (1) $\dim(Y_1)_s=\dim(Y_2)_s$ for every $s\in|S|$.
> (2) $(Y_1)_s$ is Cohen–Macaulay if, and only if, $(Y_2)_s$ is Cohen–Macaulay; the same holds for being
> Cohen–Macaulay and equidimensional.
> (3) $f_1$ has relative dimension $\leq d$ if, and only if, $f_2$ has relative dimension $\leq d$
> (see [Stacks, Tag 04NH]).
> (4) $\dim Y_1=\dim Y_2$.
> (5) $Y_1$ is Cohen–Macaulay if, and only if, $Y_2$ is Cohen–Macaulay.

```lean
variable {S' Z₁ Z₂ : AlgebraicSpaces B S hS} {g₁ : Z₁ ⟶ S'} {g₂ : Z₂ ⟶ S'}
```

```lean
theorem cor_intro_relative1 (hS' : IsNoetherianSpace hZ S') (hg₁ : IsProperHom g₁)
    (hg₁' : IsFlatHom g₁) (hg₂ : IsProperHom g₂) (hg₂' : IsFlatHom g₂)
    {E : D B S hS (pullback g₁ g₂)} (hE : FourierMukai.Invariance.IsFourierMukaiKernel g₁ g₂ E)
    (s : Representative S') :
    dimension B S hS (pullback g₁ s.hom).1 (pullback g₁ s.hom).2 =
      dimension B S hS (pullback g₂ s.hom).1 (pullback g₂ s.hom).2
```

```lean
theorem cor_intro_relative2 (hS' : IsNoetherianSpace hZ S') (hg₁ : IsProperHom g₁)
    (hg₁' : IsFlatHom g₁) (hg₂ : IsProperHom g₂) (hg₂' : IsFlatHom g₂)
    {E : D B S hS (pullback g₁ g₂)} (hE : FourierMukai.Invariance.IsFourierMukaiKernel g₁ g₂ E)
    (s : Representative S') :
    (FourierMukai.AlgebraicSpace.IsCohenMacaulay (pullback g₁ s.hom) ↔
      FourierMukai.AlgebraicSpace.IsCohenMacaulay (pullback g₂ s.hom)) ∧
      ((FourierMukai.AlgebraicSpace.IsCohenMacaulay (pullback g₁ s.hom) ∧ IsEquidimensional
        (pullback g₁ s.hom)) ↔
        (FourierMukai.AlgebraicSpace.IsCohenMacaulay (pullback g₂ s.hom) ∧ IsEquidimensional
          (pullback g₂ s.hom)))
```

```lean
theorem cor_intro_relative3 (hS' : IsNoetherianSpace hZ S') (hg₁ : IsProperHom g₁)
    (hg₁' : IsFlatHom g₁) (hg₂ : IsProperHom g₂) (hg₂' : IsFlatHom g₂)
    {E : D B S hS (pullback g₁ g₂)} (hE : FourierMukai.Invariance.IsFourierMukaiKernel g₁ g₂ E)
    (d : ℕ) :
    HasRelativeDimensionLE d B S hS g₁.hom ↔ HasRelativeDimensionLE d B S hS g₂.hom
```

```lean
theorem cor_intro_relative4 (hS' : IsNoetherianSpace hZ S') (hg₁ : IsProperHom g₁)
    (hg₁' : IsFlatHom g₁) (hg₂ : IsProperHom g₂) (hg₂' : IsFlatHom g₂)
    {E : D B S hS (pullback g₁ g₂)} (hE : FourierMukai.Invariance.IsFourierMukaiKernel g₁ g₂ E) :
    dimension B S hS Z₁.1 Z₁.2 = dimension B S hS Z₂.1 Z₂.2
```

```lean
theorem cor_intro_relative5 (hS' : IsNoetherianSpace hZ S') (hg₁ : IsProperHom g₁)
    (hg₁' : IsFlatHom g₁) (hg₂ : IsProperHom g₂) (hg₂' : IsFlatHom g₂)
    {E : D B S hS (pullback g₁ g₂)} (hE : FourierMukai.Invariance.IsFourierMukaiKernel g₁ g₂ E) :
    FourierMukai.AlgebraicSpace.IsCohenMacaulay Z₁ ↔ FourierMukai.AlgebraicSpace.IsCohenMacaulay
      Z₂
```

* `Z₁`, `Z₂`, `g₁`, `g₂` are the printed $Y_1$, $Y_2$, $f_1$, $f_2$.
* `hS'`, `hg₁` … `hg₂'`: $S'$ is Noetherian, and $g_1$ and $g_2$ are proper and flat.
* `hE`: $Z_1$ and $Z_2$ are Fourier–Mukai $S'$-partners, by the kernel `E`.
* `s : Representative S'` in (1) and (2): any morphism $\operatorname{Spec}(L)\to S'$ for a field $L$
  with $\operatorname{Spec}(L)$ in the site, and `pullback gᵢ s.hom` is the fibre
  $Z_i\times_{S'}\operatorname{Spec}(L)$.  The residue fields of the points are among them: the printed
  statement is the case $\operatorname{Spec}(\kappa(s))\to S'$ (Tag 0EMV).
* `HasRelativeDimensionLE d`: relative dimension $\leq d$ at every point of the source (Tags 04NM,
  06LR).
