/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Defs
public import FourierMukai.CategoricalPreliminaries.Defs
public import FourierMukai.IntegralTransform.Basic
public import FourierMukai.Openness.Defs
public import FourierMukai.RelativelyPerfect.Basic
public import FourierMukai.Tags.Attribute
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteType
public import StacksFrontier.AlgebraicGeometry.Spaces.NoetherianSpaces
public import StacksFrontier.AlgebraicGeometry.Spaces.UniversallyClosed

/-!
# The notions of GL26's headline statements over algebraic spaces

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26).  The
vocabulary that the statements of `FourierMukai/Statements.lean` need beyond
`FourierMukai/AlgebraicSpace/`:
Noetherian algebraic spaces, proper, flat, finite type and quasi-affine morphisms, the space
`|X|` of points with its topology, representatives `Spec k ⟶ X` of points (GL26 §2.2,
`sec:prelim_stacks_notions`, and §2.3, `sec:prelim_fm_setup`), the base-change cube of
**Setup 2.20** (`setup:fm_cube_pullback`) with the base-changed kernel `L(t')^*K` and the
fibre transform `Φ_{L(t')^*K}`, restriction of a functor to full subcategories ("fully
faithful / an equivalence on `D_qc`, on `D^b_coh`"), and the loci `fm(K)`, `FM(K)` of
**Definition 12.1** (`def:fm_locus`).

The definitions are in the `Defs.lean` files of their subjects (`FourierMukai/AlgebraicSpace/`,
`FourierMukai/CategoricalPreliminaries/`, `FourierMukai/IntegralTransform/`,
`FourierMukai/RelativelyPerfect/` and, for the loci, `FourierMukai/Openness/`), which this file
imports; `fmLocusOfIsProper` and `FMLocusOfIsProper`, defined here, are the loci with the hypotheses
of Definition 12.1.  They are built from AxiomMath's definitions and Mathlib.

## Dictionary

* `X` Noetherian (Stacks 03EA) — here: `IsNoetherianSpace X`; AxiomMath / Mathlib:
  `Space.IsNoetherian B S hS B.contains_terminal X.1`
* `f` proper (03ZM) — here: `IsProperHom f`; AxiomMath / Mathlib: `Space.IsProper B S hS f.hom`
* `f` flat (03MK, 03ML(1)) — here: `IsFlatHom f` (in `FourierMukai/AlgebraicSpace/Defs.lean`, with
  the smooth and locally finitely presented morphisms and regular spaces); AxiomMath / Mathlib:
  `Space.IsFlat B S hS f.hom`
* `f` of finite type (03XF) — here: `IsFiniteTypeHom f`; AxiomMath / Mathlib:
  `Space.IsFiniteType B S hS f.hom`
* `f` quasi-affine (03WL) — here: `IsQuasiAffineHom f`; AxiomMath / Mathlib: the body of
  `Space.IsQuasiAffineHom` (see below)
* `|X|` (03BT, 03BU) and its topology (03BY) — here: `Pts X`, `instTopologicalSpacePts X`;
  AxiomMath / Mathlib: `points`, `pointTopology`
* `|f| : |X| → |Y|` — here: `ptsMap f`; AxiomMath / Mathlib: `pointsMap`
* representative `t : Spec k ⟶ X` of `p ∈ |X|` — here: `x : Representative X`, `x.hom`,
  `x.Represents p`; AxiomMath / Mathlib: `FieldValuedPoint`, its class
* `Y₁ ×_S T`, `g_i`, `t_i`, `t'` of Setup 2.20 — here: `pullback f₁ t`, `pullback.snd f₁ t`,
  `pullback.fst f₁ t`, `cubeMap f₁ f₂ t`; AxiomMath / Mathlib: Mathlib's `pullback` in
  `AlgebraicSpaces B S hS`
* `L(t')^*K` — here: `baseChangeKernel f₁ f₂ t K`; AxiomMath / Mathlib: `pull`
* `Φ_{L(t')^*K}` — here: `fibreTransform f₁ f₂ t K`; AxiomMath / Mathlib: `transformOver`
* "`F` is fully faithful (an equivalence) on `P → Q`" — here: `FullyFaithfulOn P Q F`
  (`IsEquivalenceOn P Q F`); AxiomMath / Mathlib: Mathlib's `ObjectProperty.lift`
* `fm(K)`, `FM(K)` (Def 12.1) — here: `fmLocus f₁ f₂ K`, `FMLocus f₁ f₂ K`

## Conventions

* **The base.** GL26 works over a fixed base scheme; here it is AxiomMath's `(B, S, hS)`
  (`FourierMukai/AlgebraicSpace/Categories.lean`), and GL26's base algebraic space (also called `S`
  in [GL26]) is an object `S'` of `AlgebraicSpaces B S hS`.  Fibre products `Y₁ ×_{S'} Y₂` are
  pullbacks in `AlgebraicSpaces B S hS` (AxiomMath's `hasPullbacks`, Stacks 02X2/04TJ).
* **Noetherian** is AxiomMath's `IsNoetherian` (Stacks 03EA: quasi-compact, quasi-separated
  in the absolute sense of 03BS(3), locally Noetherian).  Its absolute quasi-separatedness
  is over `Spec ℤ`, the terminal scheme, which every big fppf site contains
  (AxiomMath's `AlgebraicGeometry.BigFppfSite.contains_terminal`).
* **Points and representatives.**  `|X|` is AxiomMath's quotient of field-valued points
  (Stacks 03BT/03BU): a field `k` whose spectrum lies in the site, a structure morphism
  `Spec k ⟶ S` and a section of `X` over it.  By the Yoneda lemma such a section is a
  morphism of algebraic spaces `Spec k ⟶ X` (`Representative.hom`), and it *represents* its
  class.  Fields are restricted to those whose spectrum is an object of the site (AxiomMath's
  model of `|X|`); GL26's statements quantify over representatives, so they are read in that
  model.  `Pts`, `ptsMap`, `Representative` and `IsClosedPt` are defined in
  `FourierMukai/AlgebraicSpace/Defs.lean`, with the statements' other definitions on points.
* **Restriction to subcategories.** GL26's `Φ_K` is a functor `D_qc(Y₁) → D_qc(Y₂)`; `transformOver`
  is defined on all of `D(𝒪)`.  "`Φ` is fully faithful (an equivalence) on `D_qc`" is rendered as:
  `Φ` maps `D_qc(Y₁)` into `D_qc(Y₂)` and the induced functor is fully faithful (an equivalence) —
  `FullyFaithfulOn (Dqc _) (Dqc _) Φ`.  The first clause holds in every situation the statements
  consider (`K ∈ D_qc` and the projections are proper, hence qcqs: Stacks 08F4, 08F5, 08FA,
  `FourierMukai/AlgebraicSpace/DqcFunctors/Defs.lean`), so it is part of the meaning, not an extra
  hypothesis.  "on `D^b_coh`" is the same with `DbCoh` (GL26: "restricts to a fully faithful functor
  (resp. an equivalence) on `D^b_coh`", `lem:equivalences_induced`).
* **Quasi-affine.** AxiomMath's `Space.IsQuasiAffineHom` (Stacks 03WL) lives in
  `StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.QuasiAffine`, which is outside the import list;
  `IsQuasiAffineHom` is its body, written out verbatim (it uses only Mathlib's
  `Scheme.IsQuasiAffine` and AxiomMath's definitions).

## References

* [GL26, Setup 2.20 and Definition 12.1]
* [Stacks, Tags 02X2, 03BT, 03BU, 03BY, 03EA, 03MK, 03ML, 03WL, 03XF, 03ZM, 08F4]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace FourierMukai.CategoricalPreliminaries

open FourierMukai.AlgebraicSpace FourierMukai.Openness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

/-! ### Restricting a functor to full subcategories -/

section Restriction

variable {C : Type*} [Category* C] {D : Type*} [Category* D]

/-- An equivalence `P → Q` induced by `F` is in particular fully faithful. -/
theorem IsEquivalenceOn.fullyFaithfulOn {P : ObjectProperty C} {Q : ObjectProperty D}
    {F : C ⥤ D} (hF : IsEquivalenceOn P Q F) : FullyFaithfulOn P Q F := by
  obtain ⟨h, _⟩ := hF
  exact ⟨h, inferInstance, inferInstance⟩

/-- For the value `false` of the parameter, `FFOrEquivOn` says that `F` restricts to a fully
faithful functor from `P` to `Q`. -/
@[simp] theorem fFOrEquivOn_false (P : ObjectProperty C) (Q : ObjectProperty D) (F : C ⥤ D) :
    FFOrEquivOn false P Q F = FullyFaithfulOn P Q F := rfl

/-- For the value `true` of the parameter, `FFOrEquivOn` says that `F` restricts to an equivalence
from `P` to `Q`. -/
@[simp] theorem fFOrEquivOn_true (P : ObjectProperty C) (Q : ObjectProperty D) (F : C ⥤ D) :
    FFOrEquivOn true P Q F = IsEquivalenceOn P Q F := rfl

end Restriction

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The loci of Definition 12.1 -/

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
def _root_.FourierMukai.Openness.fmLocusOfIsProper (_hf₁ : IsProperHom f₁) (_hf₂ : IsProperHom f₂)
    (K : D B S hS (pullback f₁ f₂)) (_hK : Dqc _ K) : Set (Pts S') :=
  fmLocus f₁ f₂ K

/-- **Definition 12.1** (`def:fm_locus`), `FM(K) = FM(K; Y₁, Y₂, S')`: for proper
`f₁ : Y₁ ⟶ S'`, `f₂ : Y₂ ⟶ S'` and `K ∈ D_qc(Y₁ ×_{S'} Y₂)`, the set of points `p ∈ |S'|` at
which `Φ_K` is an *equivalence*: `Φ_{L(t')^*K}` is an equivalence on `D_qc` for some
representative `t : Spec k ⟶ S'` of `p`.  It is `FMLocus`, which is defined without the
hypotheses.

The source statement is quoted at `fmLocusOfIsProper`. -/
@[paper GL26 "def:fm_locus" "(FM)"]
def _root_.FourierMukai.Openness.FMLocusOfIsProper (_hf₁ : IsProperHom f₁) (_hf₂ : IsProperHom f₂)
    (K : D B S hS (pullback f₁ f₂)) (_hK : Dqc _ K) : Set (Pts S') :=
  FMLocus f₁ f₂ K

end Loci

end FourierMukai.CategoricalPreliminaries
