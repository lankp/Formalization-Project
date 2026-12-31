/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Basic
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Defs
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Basic
public import TriangulatedCategories.Defs
public import TriangulatedCategories.EquivalenceOn

/-!
# Base change of an integral transform and the Fourier–Mukai loci: the notions

The notions used in the theorems of [GL26] on integral transforms, beyond the derived categories of
algebraic spaces: Noetherian algebraic spaces, proper, flat, finite type and quasi-affine morphisms,
the space `|X|` of points with its topology, representatives `Spec k ⟶ X` of points, the base change
of a kernel and of its transform, restriction of a functor to full subcategories ("fully faithful /
an equivalence on `D_qc`, on `D^b_coh`"), and the loci `fm(K)`, `FM(K)` of the points of the base at
which the transform of `K` is fully faithful, or an equivalence.

**The base change cube.**  Let `f₁ : Y₁ ⟶ S` and `f₂ : Y₂ ⟶ S` be proper flat morphisms and
`t : T ⟶ S` a morphism of Noetherian algebraic spaces ([GL26, Setup 2.20]).  Base change along `t`
gives `t_i : Y_i ×_S T ⟶ Y_i`, `g_i : Y_i ×_S T ⟶ T` and `t' : Y₁ ×_S Y₂ ×_S T ⟶ Y₁ ×_S Y₂`, and a
kernel `K` on `Y₁ ×_S Y₂` has the *base change* `L(t')^*K`, whose transform is the *fibre transform*
`Φ_{L(t')^*K}`.

The definitions are in the `Defs.lean` files of their subjects (`library/AlgebraicSpaceTheory/`,
`library/TriangulatedCategories/`,
`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/IntegralTransform/`,
`library/TopicsForDerivedCategoriesInGeometry/RelativelyPerfect/` and, for the loci,
`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Openness/`), which this file
imports; `fmLocusOfIsProper` and `FMLocusOfIsProper`, defined here, are the loci for `f_i` proper
and `K ∈ D_qc(Y₁ ×_S Y₂)` ([GL26, Definition 12.1]).

## Dictionary

* `X` Noetherian (Stacks 03EA) — here: `IsNoetherianSpace X`; AxiomMath / Mathlib:
  `Space.IsNoetherian B S hS B.contains_terminal X.1`
* `f` proper (03ZM) — here: `IsProperHom f`; AxiomMath / Mathlib: `Space.IsProper B S hS f.hom`
* `f` flat (03MK, 03ML(1)) — here: `IsFlatHom f` (in
  `library/AlgebraicSpaceTheory/AlgebraicSpaces/Defs.lean`, with
  the smooth and locally finitely presented morphisms and regular spaces); AxiomMath / Mathlib:
  `Space.IsFlat B S hS f.hom`
* `f` of finite type (03XF) — here: `IsFiniteTypeHom f`; AxiomMath / Mathlib:
  `Space.IsFiniteType B S hS f.hom`
* `f` quasi-affine (03WL) — here: `IsQuasiAffineHom f`; AxiomMath / Mathlib:
  `Space.IsQuasiAffineHom`
* `|X|` (03BT, 03BU) and its topology (03BY) — here: `Pts X`, `instTopologicalSpacePts X`;
  AxiomMath / Mathlib: `points`, `pointTopology`
* `|f| : |X| → |Y|` — here: `ptsMap f`; AxiomMath / Mathlib: `pointsMap`
* representative `t : Spec k ⟶ X` of `p ∈ |X|` — here: `x : Representative X`, `x.hom`,
  `x.Represents p`; AxiomMath / Mathlib: `FieldValuedPoint`, its class
* `Y₁ ×_S T`, `g_i`, `t_i`, `t'` of the base change cube — here: `pullback f₁ t`,
  `pullback.snd f₁ t`, `pullback.fst f₁ t`, `cubeMap f₁ f₂ t`; AxiomMath / Mathlib: Mathlib's
  `pullback` in `AlgebraicSpaces B S hS`
* `L(t')^*K` — here: `baseChangeKernel f₁ f₂ t K`; AxiomMath / Mathlib: `pull`
* `Φ_{L(t')^*K}` — here: `fibreTransform f₁ f₂ t K`; AxiomMath / Mathlib: `transformOver`
* "`F` is fully faithful (an equivalence) on `P → Q`" — here: `FullyFaithfulOn P Q F`
  (`IsEquivalenceOn P Q F`); AxiomMath / Mathlib: Mathlib's `ObjectProperty.lift`
* `fm(K)`, `FM(K)` — here: `fmLocus f₁ f₂ K`, `FMLocus f₁ f₂ K`

## Conventions

* **The base.** All algebraic spaces are over a fixed base scheme `S` of the site `B`, given by
  `(B, S, hS)`
  (`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Categories.lean`),
  and the base algebraic space of the integral transforms, called `S` above, is an object `S'` of
  `AlgebraicSpaces B S hS`.  Fibre products `Y₁ ×_{S'} Y₂` are pullbacks in
  `AlgebraicSpaces B S hS`.
* **Noetherian** means quasi-compact, quasi-separated in the absolute sense and locally Noetherian
  ([Stacks, Tag 03EA]).  The absolute quasi-separatedness is over `Spec ℤ`, the terminal scheme,
  which every big fppf site contains (`AlgebraicGeometry.BigFppfSite.contains_terminal`).
* **Points and representatives.**  `|X|` is the quotient of the field-valued points
  ([Stacks, Tag 03BT]): a field `k` whose spectrum lies in the site, a structure morphism
  `Spec k ⟶ S` and a section of `X` over it.  By the Yoneda lemma such a section is a morphism of
  algebraic spaces `Spec k ⟶ X` (`Representative.hom`), and it *represents* its class.  Fields are
  restricted to those whose spectrum is an object of the site.  `Pts`, `ptsMap`, `Representative`
  and `IsClosedPt` are defined in `library/AlgebraicSpaceTheory/AlgebraicSpaces/Defs.lean`, with the
  other definitions on points.
* **Restriction to subcategories.** `Φ_K` is a functor `D_qc(Y₁) → D_qc(Y₂)`; `transformOver` is
  defined on all of `D(𝒪)`.  "`Φ` is fully faithful (an equivalence) on `D_qc`" is rendered as: `Φ`
  maps `D_qc(Y₁)` into `D_qc(Y₂)` and the induced functor is fully faithful (an equivalence) —
  `FullyFaithfulOn (Dqc _) (Dqc _) Φ`.  The first clause holds if `K ∈ D_qc` and `f₁` is proper:
  `Lf^*`, `⊗^L`, and `Rf_*` for `f` quasi-compact and quasi-separated, preserve `D_qc`.  "on
  `D^b_coh`" is the same with `DbCoh`.
* **Quasi-affine.** `IsQuasiAffineHom f` says that the base change of `f` to every scheme is a
  quasi-affine morphism of schemes, as `Space.IsQuasiAffineHom` does ([Stacks, Tag 03WL]).

## References

* [GL26, Setup 2.20 and Definition 12.1]
* [Stacks, Tags 02X2, 03BT, 03BU, 03BY, 03EA, 03MK, 03ML, 03WL, 03XF, 03ZM, 08F4]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace DCAG.CategoricalPreliminaries

open DCAG.AlgebraicSpace DCAG.Openness

universe u

attribute [local instance 10000] HasDerivedCategory.standard

/-! ### Restricting a functor to full subcategories -/

section Restriction

variable {C : Type*} [Category* C] {D : Type*} [Category* D]

end Restriction

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The loci of full faithfulness and of equivalence -/

section Loci

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- **Definition 12.1** (`def:fm_locus`), `fm(K) = fm(K; Y₁, Y₂, S')`: let `f₁ : Y₁ ⟶ S'` and
`f₂ : Y₂ ⟶ S'` be proper morphisms of algebraic spaces and `K ∈ D_qc(Y₁ ×_{S'} Y₂)`.  `Φ_K` is
*fully faithful at* `p ∈ |S'|` if `Φ_{L(t')^*K}` is fully faithful on `D_qc` for some
representative `t : Spec k ⟶ S'` of `p`; `fm(K)` is the set of these points.  It is `fmLocus`,
which is defined without the hypotheses.

Source statement: Let $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ be proper morphisms of
algebraic spaces, and let $K\in D_{\operatorname{qc}}(Y_1 \times_{S} Y_2 )$. For a representative
$t\colon \operatorname{Spec}(k) \to S$ of $p\in |S|$, denote by $t^\prime\colon Y_1 \times_S Y_2
\times_S \operatorname{Spec}(k) \to Y_1 \times_S Y_2$ the induced morphism. We say that $\Phi_K$ is
\textbf{fully faithful} (resp.\ an \textbf{equivalence}) \textbf{at} $p\in |S|$ if
$\Phi_{\mathbf{L}(t^\prime)^\ast K}$ is such on $D_{\operatorname{qc}}$ for some representative $t$
of $p$. Denote by $\operatorname{fm}(K; Y_1,Y_2,S)$ (resp.\ $\operatorname{FM}(K; Y_1,Y_2,S)$) the
collection of $p\in |S|$ where $\Phi_K$ is fully faithful (resp.\ an equivalence) at $p$. If
$Y_1=Y_2=Y$, we write this as $\operatorname{fm}(K; Y,S)$ (resp.\ $\operatorname{FM}(K; Y,S)$). In
the case $S=\operatorname{Spec}(R)$ is an affine scheme, then we simply write $\operatorname{fm}(K;
Y_1,Y_2,R)$ and $\operatorname{fm}(K; Y,R)$ (resp.\ $\operatorname{FM}(K; Y_1,Y_2,R)$ and
$\operatorname{FM}(K; Y,R)$). We will just write $\operatorname{fm}(K)$ and $\operatorname{FM}(K)$
whenever $Y_1,Y_2,S$ are understood. -/
@[paper GL26 "def:fm_locus" "(fm)"]
def _root_.DCAG.Openness.fmLocusOfIsProper (_hf₁ : IsProperHom f₁) (_hf₂ : IsProperHom f₂)
    (K : D B S hS (pullback f₁ f₂)) (_hK : Dqc _ K) : Set (Pts S') :=
  fmLocus f₁ f₂ K

/-- **Definition 12.1** (`def:fm_locus`), `FM(K) = FM(K; Y₁, Y₂, S')`: for proper
`f₁ : Y₁ ⟶ S'`, `f₂ : Y₂ ⟶ S'` and `K ∈ D_qc(Y₁ ×_{S'} Y₂)`, the set of points `p ∈ |S'|` at
which `Φ_K` is an *equivalence*: `Φ_{L(t')^*K}` is an equivalence on `D_qc` for some
representative `t : Spec k ⟶ S'` of `p`.  It is `FMLocus`, which is defined without the
hypotheses.

The source statement is quoted at `fmLocusOfIsProper`. -/
@[paper GL26 "def:fm_locus" "(FM)"]
def _root_.DCAG.Openness.FMLocusOfIsProper (_hf₁ : IsProperHom f₁) (_hf₂ : IsProperHom f₂)
    (K : D B S hS (pullback f₁ f₂)) (_hK : Dqc _ K) : Set (Pts S') :=
  FMLocus f₁ f₂ K

end Loci

end DCAG.CategoricalPreliminaries
