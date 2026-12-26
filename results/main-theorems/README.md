# How a statement of `Preprints/` is read

For an author who does not know Lean.  Each page `<KEY>.md` of this folder gives the main theorems
of one preprint, as printed and in Lean, and the notions special to it; this page explains what all
of them share.  The Lean statements are in [`Preprints/`](../../Preprints), one theorem for each
result, named after its label; `Spaces/` and `Full/` hold those that need more of AxiomMath.  A
number such as 021R is a tag of the Stacks Project: the notion is, or unfolds to, the definition of
AxiomMath or Mathlib with this tag.  "File" is relative to [`FourierMukai/`](../../FourierMukai).

| Page | Its statements |
|---|---|
| `GL26.md` | [GL26], Theorems 1.2 and 1.3, Corollary 1.4, Theorems 1.5 to 1.7, Example 1.8 |
| `GL26b.md` | [GL26b], Theorems 1.1 and 1.3 |
| `LP26.md` | [LP26], Theorem 1.1, Corollary 1.2 |
| `Lan26g.md` | [Lan26g], Examples 1.2 and 1.3, Theorem 1.5, Proposition 1.6, Corollary 1.7, Propositions 1.8 to 1.10, Corollary 1.11 |
| `Lan26k.md` | [Lan26k], Theorem 1.2, Corollaries 1.3 and 1.4 |
| `Lan26l.md` | [Lan26l], Theorem 1.2, Proposition 1.3, Corollaries 1.4 and 1.5 |

## The shape of a statement

```lean
theorem thm_smoothness (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {E : D B S hS (Limits.pullback f₁ f₂)}
    (hE : FourierMukai.Invariance.IsFourierMukaiKernel f₁ f₂ E) :
    List.TFAE [IsSmoothHom f₁, IsSmoothHom f₂, Perf _ E]
```

This is [GL26b, Theorem 1.1].  What stands before the last colon is given or assumed, each item with
a name (`hS'`, `hE`); what follows is the claim.  Objects used by several theorems are introduced
once, in a line `variable` above them; here these are the spaces `S'`, `Y₁`, `Y₂` and the morphisms
`f₁ : Y₁ ⟶ S'`, `f₂ : Y₂ ⟶ S'`.  A `_` stands for something Lean finds by itself: `Perf _ E` is
"`E` is perfect on the space on which it lives".

Before the claim, round brackets, braces and square brackets all introduce what is given or assumed.  What stands in
braces Lean reads off from the rest, and what stands in square brackets, mostly a property or a
structure, it finds by itself; for the meaning of the statement the three are the same.

| Lean | reads |
|---|---|
| `X ⟶ Y`, `F : C ⥤ D`, `X ≅ Y` | a morphism, a functor, an isomorphism |
| `f ≫ g`, `F ⋙ G` | first `f`, then `g`; first `F`, then `G` |
| `F ⊣ G` | `F` is left adjoint to `G` |
| `E⟦n⟧`, `IsZero E` | the shift $E[n]$; $E \cong 0$ |
| `Nonempty (X ≅ Y)` | `X` and `Y` are isomorphic |
| `P ∧ Q`, `P ↔ Q` | `P` and `Q`; `P` if and only if `Q` |
| `List.TFAE [P, Q, R]` | `P`, `Q` and `R` are equivalent |
| `(_ : P)` | an item without a name: before the claim and after `∀` an assumption, after `∃` a part of the claim |
| `∃ _ : P, Q` | `P` holds, and so does `Q` |
| `A ≃ B` | a bijection |
| `Set.range f`, `f ⁻¹' U`, `Uᶜ` | the image of `f`, the preimage of `U`, the complement of `U` |
| `ObjectProperty C`, `P.FullSubcategory` | a property of objects of `C`, and the full subcategory of the objects that have it |
| `P.ι` | the inclusion of the full subcategory of `P` |
| `sorry` | the place of the proof: `Preprints/` only states, and the library proves ([`VERIFICATION.md`](../VERIFICATION.md)) |

`let x := a` abbreviates.  `letI := a` and `haveI := a` tell Lean which structure to use, or a fact
that a definition needs; they assume nothing and claim nothing.

## The site and the base: `B`, `S`, `hS`, `hZ`, `u`

The Stacks Project defines algebraic spaces as sheaves on a chosen big fppf site.  Lean names the
choice.

| Lean | meaning |
|---|---|
| `B : BigFppfSite` | a big fppf site: all schemes below a size bound, closed under the usual constructions, with their fppf coverings (021R) |
| `S : Scheme`, `hS : B.Contains S` | a base scheme that belongs to the site.  Every algebraic space and every morphism is over `S` |
| `hZ : B.Contains (⊤_ Scheme)` | in the theorems on algebraic spaces: `Spec ℤ` belongs to the site, which is true of every site; "quasi-separated" and "Noetherian" refer to it |
| `u` | the universe: a set, a ring or a scheme "of `u`" is what the papers call a set, a ring or a scheme, and direct sums are indexed by sets of `u` |

`B` and `S` are arbitrary: a theorem holds for every choice, and every set of schemes lies in some
site.  They have no counterpart in the preprints.  In particular `S` is **not** the base of the
families, which is an algebraic space of its own and is called `S'` when the preprint calls it `S`.
One may think of `S` as `Spec ℤ`.  `Spec k` enters with `hk`, "it belongs to the site", and
`σ : Spec k ⟶ S`.

## Algebraic spaces, morphisms, points

| Lean | meaning | file |
|---|---|---|
| `X : AlgebraicSpaces B S hS` | an algebraic space over `S`: an fppf sheaf with representable diagonal and a surjective étale morphism from a scheme (025Y); morphisms are those of sheaves | AxiomMath |
| `X.1`, `f.hom` | `X` as a sheaf, `f` as a morphism of sheaves; `X.2` is the proof that `X` is an algebraic space | AxiomMath |
| `U : BigFppfOver B S hS` | a scheme over `S` that belongs to the site; `(BigFppfOver.toScheme B S hS).obj U` is the scheme itself | AxiomMath |
| `yonedaSpace B S hS U`, `schemeSpace U` | the scheme `U`, regarded as an algebraic space (025Z) | AxiomMath |
| `fieldSpace hS hk σ` | `Spec k`, with structure morphism `σ`, regarded as an algebraic space | `AlgebraicSpace/Defs.lean` |
| `pullback f₁ f₂` | the fibre product $Y_1 \times_{S'} Y_2$, with projections `pullback.fst f₁ f₂` and `pullback.snd f₁ f₂` | Mathlib |
| `IsNoetherianSpace hZ X` | quasi-compact, quasi-separated, and étale locally a locally Noetherian scheme (03EA) | `AlgebraicSpace/Defs.lean` |
| `IsProperHom f` | separated, of finite type and universally closed (03ZM) | same |
| `IsFlatHom f`, `IsSmoothHom f` | flat, smooth: the morphisms of schemes that `f` induces on étale charts of source and target are (03MK, 03ZC) | same |
| `IsGorensteinHom f`, `Space.IsGorenstein B S hS f.hom` | `f` is Gorenstein (0E14); the first abbreviates the second | `AlgebraicSpace/Gorenstein/Defs.lean` |
| `IsEtale B S hS f.hom`, `IsOpenImmersion B S hS f.hom` | `f` is étale (03FR), an open immersion (02YU) | AxiomMath |
| `Pts X`, `ptsMap f`, `IsClosedPt p` | the topological space $\lvert X\rvert$ (03BU, 03BY), the map $\lvert f\rvert$, a closed point | `AlgebraicSpace/Defs.lean` |
| `x : Representative X` | a representative of a point: a field `k` with `Spec k` in the site, and a morphism `x.hom : Spec k ⟶ X` | same |
| `x.Represents p`, `x.point` | `x` represents `p`; the point that `x` represents.  Two representatives have the same point when they agree after passing to a common extension of their fields | same |

Every point has a representative over a field of the site.  A statement about "every representative"
is about those over fields of the site.

## Derived categories

| Lean | meaning | file |
|---|---|---|
| `D B S hS X` | $D(X)$: the unbounded derived category of all $\mathcal{O}_X$-modules on the small étale site of `X` | `AlgebraicSpace/DerivedCategory/Defs.lean` |
| `Dqc X` | $D_{\mathrm{qc}}(X)$: all cohomology sheaves are quasi-coherent.  It is a full subcategory of $D(X)$, not the derived category of quasi-coherent sheaves | same |
| `Dbqc X` | $D^b_{\mathrm{qc}}(X)$: moreover, only finitely many cohomology sheaves are nonzero | same |
| `DbCoh X` | $D^b_{\mathrm{coh}}(X)$: the pseudo-coherent objects of $D^b_{\mathrm{qc}}(X)$.  For `X` Noetherian these are the bounded objects with coherent cohomology (`dbCoh_iff_of_isNoetherian`) | same |
| `Perf X` | $\operatorname{Perf}(X)$: étale locally isomorphic to a bounded complex of direct summands of finite free modules (08G5) | same |
| `pull f`, `push f` | $\mathbf{L}f^*$ and $\mathbf{R}f_*$, on all of $D(-)$ | same |
| `((tensor X).obj E).obj F`, `tensorObj E F` | $E \otimes^{\mathbf{L}} F$ | same |
| `structureObj X` | $\mathcal{O}_X$, in degree zero | `IntegralTransform/Kernels/Defs.lean` |

`Dqc X`, `DbCoh X` and `Perf X` are properties of objects of $D(X)$: `DbCoh X E` reads
"$E \in D^b_{\mathrm{coh}}(X)$".

Some theorems of [Lan26k] and [Lan26l] are about schemes and any exact equivalence.  They use
$\mathcal{O}_X$-modules for the Zariski topology:

| Lean | meaning |
|---|---|
| `BoundedCoherentDerived X` | $D^b_{\mathrm{coh}}(X)$ of a scheme `X`: the objects of the derived category of all $\mathcal{O}_X$-modules with bounded, coherent cohomology (01BV) |
| `[Φ.CommShift ℤ] [Φ.IsTriangulated]` | the functor `Φ` is exact: it comes with isomorphisms $\Phi(E[n]) \cong \Phi(E)[n]$, compatible with sums of shifts, and takes distinguished triangles to distinguished triangles |
| `modulesLinearOverField k f`, `Φ.Linear k` | the $k$-linear structure on the $\mathcal{O}_X$-modules, and so on the derived category, of $f \colon X \to \operatorname{Spec}(k)$: a scalar acts through its image in the functions; and that `Φ` is $k$-linear for these structures |

## Integral transforms and partners

| Lean | meaning | file |
|---|---|---|
| `transformOver f₁ f₂ K` | $\Phi_K = \mathbf{R}(p_2)_*(\mathbf{L}p_1^*(-) \otimes^{\mathbf{L}} K)$, for `K` on $Y_1 \times_{S'} Y_2$, as a functor $D(Y_1) \to D(Y_2)$ | `IntegralTransform/Defs.lean` |
| `baseChangeKernel f₁ f₂ t K` | $\mathbf{L}(t')^*K$, for `t : T ⟶ S'` and $t' \colon (Y_1 \times_{S'} T) \times_T (Y_2 \times_{S'} T) \to Y_1 \times_{S'} Y_2$ | same |
| `fibreTransform f₁ f₂ t K` | the transform over `T` with this kernel; for `t = x.hom`, the transform $\Phi_K$ "at the point" | same |
| `FullyFaithfulOn P Q F` | `F` maps the objects with `P` to objects with `Q`, and the functor between these full subcategories is fully faithful | `CategoricalPreliminaries/Defs.lean` |
| `IsEquivalenceOn P Q F` | the same, and that functor is an equivalence | same |
| `IsFourierMukaiKernel f₁ f₂ E` | $E \in D^b_{\mathrm{coh}}(Y_1 \times_{S'} Y_2)$, and $\Phi_E$ restricts to an equivalence $D^b_{\mathrm{coh}}(Y_1) \to D^b_{\mathrm{coh}}(Y_2)$: "partners given by `E`" in [GL26b] and [Lan26k] | `Invariance/Defs.lean` |
| `Openness.AreFourierMukaiPartners f₁ f₂` | some $K \in D^b_{\mathrm{coh}}(Y_1 \times_{S'} Y_2)$ gives an equivalence $D_{\mathrm{qc}}(Y_1) \to D_{\mathrm{qc}}(Y_2)$: "partners" in [GL26] | `Openness/Defs.lean` |

So "$\Phi_K$ is an equivalence" is `IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K)`.
$\Phi_K$ is a triangulated functor (`isTriangulated_transformOver`).  For proper morphisms to a
Noetherian `S'` the two notions of partners agree, by [GL26, Remark 2.6].  None of these definitions
asks that $f_1$ and $f_2$ be proper or flat; a theorem that needs it says so.

How AxiomMath's definitions compare with the Stacks Project, one by one, is in
[`AXIOMMATH_MAP.md`](../AXIOMMATH_MAP.md).
