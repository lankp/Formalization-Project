# [Lan26m], *Bondal–Orlov localization for klt type singularities*: the results of the introduction

For Theorem 1.4: the printed statement, the Lean statement as it stands in
`Preprints/Full/Lan26m.lean`, and what its hypotheses and notions mean.  The [first page](README.md) of
this folder says how such a statement is read, and explains the notions that all preprints share.  The
other theorem and the corollary of the introduction are not formalized yet.  The printed $Z$ is `T`.

## The functor and the two conditions

The definitions are in `DirectImageLocalization/Defs.lean`.

* `quotientPush f hX hf hT`: the functor $\Phi^T_f$ of Definition 2.12.  Its source is the Verdier quotient
  of $D^b_{\mathrm{coh},|f|^{-1}(T)}(Y)$ by the objects $E$ with $\mathbf{R}f_*E\cong 0$, its target is
  $D^b_{\mathrm{coh},T}(X)$, and its composite with the quotient functor is $\mathbf{R}f_*$.
* `IsStructureUnitIso f`: the unit $\mathcal O_X\to\mathbf{R}f_*\mathcal O_Y$ is an isomorphism
  (Definition 2.7).
* `FibreDimensionLE f _ e`: $\dim(Y\times_X\operatorname{Spec}(\kappa(x)))\leq e$ for every $x\in|X|$, where
  $\operatorname{Spec}(\kappa(x))\to X$ is the residue field of $X$ at $x$ (Tag 0EMV) and the dimension is
  that of an algebraic space (Tag 04N6).  The empty fibre has dimension $-\infty$.

## Theorem 1.4 (`thm:intro-cd2`)

> Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces with
> $\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$.
> Suppose that $\dim (Y \times_X \operatorname{Spec}(\kappa(x))) \leq 2$ for every $x \in |X|$.
> Then $\Phi^Z_f$ is an equivalence for every closed subset $Z \subseteq |X|$.

```lean
variable (f : Y ⟶ X) (hX : IsNoetherianSpace X) (hf : IsProperHom f) {T : Set (Pts X)}
  (hT : IsClosed T)
```

```lean
theorem thm_intro_cd2 (h : IsStructureUnitIso f) (h2 : FibreDimensionLE f hX.2.1 2) :
    (quotientPush f hX hf hT).IsEquivalence
```

* `hX`, `hf`: $X$ is Noetherian and $f$ is proper.  Then $Y$ is Noetherian, so this is not assumed.
* `hT`: the subset $T$ of $|X|$ is closed.
* `h`: the condition $\mathcal O_X\cong\mathbf{R}f_*\mathcal O_Y$.
* `h2`: the fibres of $f$ have dimension at most two.
