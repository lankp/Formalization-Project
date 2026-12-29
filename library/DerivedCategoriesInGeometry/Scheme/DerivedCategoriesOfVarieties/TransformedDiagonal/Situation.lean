/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/TransformedDiagonal/Situation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.TransformedDiagonal.Kunneth
public import SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Basic
public import Preliminaries.DerivedCategories.StrongGenerator.PerfectProperSmooth
import Preliminaries.Tags.StacksAttribute

/-!
# The transformed resolution of the diagonal in Situation [Stacks, Tag 0G08]

Let `k` be a field, let `X` and `Y` be schemes proper and smooth over `k`, let
`F : D_perf(𝒪_X) ⥤ D_perf(𝒪_Y)` be a `k`-linear exact fully faithful functor, and let

`… → ℰ₁ ⊠ 𝒢₁ → ℰ₀ ⊠ 𝒢₀ → 𝒪_Δ → 0`

be a resolution of the diagonal of `X` by external tensor products of finite locally free
modules. That is Situation [Stacks, Tag 0G08], and
`AlgebraicGeometry.exists_kunnethComplex_of_tensorPairings` states there the conclusion of
[Stacks, Tag 0G0A]: the complex

`… → ℰ₂ ⊠ F(𝒢₂) → ℰ₁ ⊠ F(𝒢₁) → ℰ₀ ⊠ F(𝒢₀)`

on `X ×_k Y`, with the differentials of the resolution read through an identification of Hom
groups carrying each pure map `a ⊠ b` to `a ⊠ F(b)`.

`AlgebraicGeometry.DiagonalResolution.kunnethComplex` of
`DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.TransformedDiagonal.Kunneth` builds
that complex
from three inputs, `hbox`, `himage` and `hker`. What this file contributes is that **`hker` is
not an input**: at the hypotheses of [Stacks, Tag 0G08] it follows from the other two, once
those are stated in the canonical Künneth shape. So the complex rests on one statement, taken
at each of the two products, and nothing else.

## The shape of the Künneth input

`AlgebraicGeometry.IsTensorPairing` says of a pairing of two `k`-modules `M` and `N`, extended
additively to formal integral combinations of pairs, that it is surjective and that its kernel
is exactly the subgroup of `k`-bilinearity relations — equivalently, that the induced `k`-linear
map `M ⊗_k N ⟶ P` is bijective. Taking `M` and `N` to be the Hom groups of the two families of
factors, that is the Künneth formula for Ext of [Stacks, Tag 0FXZ] in degree `q = 0`.

It is phrased through `FreeAbelianGroup` rather than as the bijectivity of a map out of
`M ⊗_k N` because the library does not construct that map: doing so needs the
bi-`k`-linearity of `⊠` on morphisms, where the available
`AlgebraicGeometry.externalTensorProductMap_add_left` and its companions give only
bi-additivity. The two formulations are equivalent, and the one used here is the one the
existing `hbox` and `himage` already have, strengthened by the kernel clause.

## Why `hker` is the clause that can be discharged

The implementation notes of
`DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.TransformedDiagonal.Kunneth` record
that no two
of `hbox`, `himage` and `hker` imply the third: surjectivity with a known kernel on one side
gives, through a common kernel, an injection into the other side and no more. That is right about
the three as stated. What changes here is that each Künneth input is strengthened from
"surjective" to "surjective with the bilinearity relations for its kernel", at which point both
kernels are *named* — each is the kernel of
`AlgebraicGeometry.freeAbelianGroupToTensor` — and the comparison becomes a statement about the
two subgroups of relations rather than about the two Hom groups.

Those two subgroups correspond because the pairings differ only by reindexing the second factor
along `Hom(𝒢ᵢ, 𝒢ⱼ) ≃ Hom(F(𝒢ᵢ), F(𝒢ⱼ))`, and that bijection is `k`-linear:
`AlgebraicGeometry.DiagonalResolution.secondFactorLinearEquiv` upgrades
`AlgebraicGeometry.DiagonalResolution.secondFactorHomEquiv` to a `k`-linear equivalence. Its
three steps are each `k`-linear — `DerivedCategory.singleFunctor` is a `k`-linear functor,
`CategoryTheory.ObjectProperty.homMk` is the identity on the underlying `k`-module of a Hom
group of a full subcategory, and `F` is `k`-linear by hypothesis — and the middle one is what
the notes of `…TransformedDiagonal.Kunneth` list as missing, "nothing records that
`CategoryTheory.ObjectProperty.homMk` is additive". Reindexing by a `k`-linear equivalence is
`M ⊗ e` on the tensor product, hence injective, so it carries one subgroup of relations exactly
onto the other.

This is also where the `k`-linearity of `F` of [Stacks, Tag 0G08] is consumed, and consumed
unavoidably: the notes of `…TransformedDiagonal.Kunneth` exhibit a formal combination,
`(a • a', b) - (a', a • b)`, that lies in the kernel of the box pairing for every `F` and in the
kernel of the transformed pairing only when `F(a • b) = a • F(b)`.

## Main definitions

* `AlgebraicGeometry.freeAbelianGroupToTensor`: the additive map
  `FreeAbelianGroup (M × N) ⟶ M ⊗_k N` sending a generator to a pure tensor. Its kernel is the
  subgroup of `k`-bilinearity relations.
* `AlgebraicGeometry.IsTensorPairing`: a pairing exhibits its target as `M ⊗_k N`.

## Main results

* `AlgebraicGeometry.surjective_freeAbelianGroupToTensor`: the pure tensors span `M ⊗_k N`.

## Implementation notes

*Which of the two Künneth inputs is available, and where the tag is registered.* The input on
`X ×_k X`, `hbox`, **is** available: it is
`AlgebraicGeometry.DiagonalResolution.isTensorPairing_boxPairing` of
`Scheme.DerivedCategoriesOfVarieties.TransformedDiagonal.SituationBoxPairing`, and
`AlgebraicGeometry.exists_kunnethComplex_of_imagePairing` there is
`AlgebraicGeometry.exists_kunnethComplex_of_tensorPairings` with that hypothesis discharged,
carrying the one remaining input and nothing else. No statement carrying a Künneth input is
registered under [Stacks, Tag 0G0A]: the tag sits on the generic declarations of
`DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.TransformedDiagonal.Basic` and on
the statement
at the hypotheses of [Stacks, Tag 0G08] that carries none.

Through the duality of the box product `hbox` is the surjectivity of
`Γ(X, 𝒜) ⊗_k Γ(X, ℬ) ⟶ Γ(X ×_k X, 𝒜 ⊠ ℬ)` for finite locally free `𝒜` and `ℬ`, and the two
things that reduction needs are now both proved: the value of
`AlgebraicGeometry.externalTensorDualTensorHomEquiv` at a pure map `a ⊠ b`, which is
`AlgebraicGeometry.app_externalTensorDualTensorHomEquiv_externalTensorProductMap`, and the global
degree-zero Künneth statement for sections, which is
`AlgebraicGeometry.bijective_globalBoxSectionMap_of_isProper` — the chart-local
`DCAG.FibreProductAffineChart.Chart.boxSectionOfTensor_surjective` glued over a finite affine
covering.

*What the input on `X ×_k Y` would still take.* `himage` is the same canonical statement at the
other product, where the second factor is `F(𝒢ᵢ)` and the Hom groups are those of the derived
category. It is **not** reachable by the route that discharges `hbox`, and not for one reason but
two.

* *The duality route does not run there.* The proof of `hbox` turns a Hom group into a group of
  global sections using that both of its arguments are finite locally free modules in degree
  zero. `F(𝒢ᵢ)` is an arbitrary perfect complex — nothing in [Stacks, Tag 0G08] makes it a module
  — so `AlgebraicGeometry.dualTensorHomLinearEquiv` does not apply to it, and
  `AlgebraicGeometry.bijective_globalBoxSectionMap_of_isProper` is a statement about
  quasi-coherent modules and not about objects of `D(𝒪_Y)`.
* *[Stacks, Tag 0FXZ] as the library has it is about objects, and `himage` is about elements.*
  `DCAG.Cohomology.DerivedKunnethExt.isIso_kunnethExtMap_fibreProduct` asserts the
  invertibility of `DCAG.Cohomology.DerivedKunnethExt.kunnethExtMap`, a morphism of objects of
  `D(𝒪_S)`; `himage` says which *elements* of a Hom group the pure maps `a ⊠ c` hit. Nothing in
  the library computes `kunnethExtMap` at a pure tensor, so an invertible comparison of the two
  Hom groups does not give the surjectivity clause of `AlgebraicGeometry.IsTensorPairing`, let
  alone its kernel clause. This gap is independent of the model and is the one that is not a
  matter of spelling.

  On top of it there is the model mismatch: `kunnethExtMap` is *defined* under
  `attribute [local instance] CategoryTheory.HasDerivedCategory.standard`
  (`StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.KunnethMapForExt`), so the
  standard model's morphism universe is written into the constant's argument types, while
  `AlgebraicGeometry.perfectDerived` takes no `HasDerivedCategory` binder and is therefore pinned
  to the locally small model. There is consequently no statement of [Stacks, Tag 0FXZ] at the
  Hom groups occurring here to prove; making one expressible means turning that local attribute
  into a binder in `…KunnethMapForExt` and in every file the definition is built from, and the
  notes of `…TransformedDiagonal.Kunneth` list what making it *provable* would then take.

What the hypotheses `[F.CommShift ℤ]` and `[F.IsTriangulated]` of [Stacks, Tag 0G08] contribute
here is the additivity of `F`, which `CategoryTheory.Functor.Linear` asks for as a prerequisite.
They do not reduce the Künneth input on `X ×_k Y` to the one on `X ×_k X`: exactness of `F`
collapses the source's sum over `p` to its `p = 0` summand — the vanishing of
`Ext^{-p}_Y(F(𝒢ᵢ), F(𝒢ⱼ))` for `p > 0`, which is
`AlgebraicGeometry.DiagonalResolution.subsingleton_hom_map_secondFactor_shift` above — but the
first equality of that display, the Künneth formula on `X ×_k Y`, is not a consequence of the
Künneth formula on `X ×_k X`.

*Where the smoothness and properness hypotheses go.* Properness of `X` is consumed, in the proof
of `hbox`: `AlgebraicGeometry.bijective_globalBoxSectionMap_of_isProper` spends it twice, once as
quasi-compactness, to make the affine coverings of the two factors finite, and once as
separatedness, to make their pairwise intersections affine. Both uses are load-bearing, and
without the first the statement is false — the notes of `…TransformedDiagonal.Kunneth` exhibit a
resolution of the diagonal of `X = ∐_{n : ℕ} Spec k`, which is not quasi-compact, for which
`hbox` fails because the pure maps span only the morphisms of finite rank. Smoothness is **not**
consumed anywhere, by this file or by `…SituationBoxPairing`; it is carried because the statement
is the one of [Stacks, Tag 0G08], where it is what the section's later lemmas need.

## References

* [Stacks Project, Tag 0FXZ](https://stacks.math.columbia.edu/tag/0FXZ)
* [Stacks Project, Tag 0G08](https://stacks.math.columbia.edu/tag/0G08)
* [Stacks Project, Tag 0G0A](https://stacks.math.columbia.edu/tag/0G0A)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DCAG.Cohomology.PerfectComplexes

universe u

namespace AlgebraicGeometry

/-! ### Pairings that exhibit a group as a tensor product -/

section TensorPairing

variable (k : Type*) [CommRing k] (M N : Type*) [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N]

/-- The additive map `FreeAbelianGroup (M × N) ⟶ M ⊗_k N` carrying a formal generator `(m, n)`
to the pure tensor `m ⊗ n`. Its kernel is the subgroup of formal integral combinations of pairs
cut out by the `k`-bilinearity relations, and nothing else. -/
def freeAbelianGroupToTensor : FreeAbelianGroup (M × N) →+ TensorProduct k M N :=
  FreeAbelianGroup.lift fun p => p.1 ⊗ₜ[k] p.2

/-- The map `freeAbelianGroupToTensor` carries the formal generator `(m, n)` to `m ⊗ n`. -/
@[simp]
theorem freeAbelianGroupToTensor_of (p : M × N) :
    freeAbelianGroupToTensor k M N (FreeAbelianGroup.of p) = p.1 ⊗ₜ[k] p.2 :=
  FreeAbelianGroup.lift_apply_of _ _

/-- **Every element of `M ⊗_k N` is a formal integral combination of pure tensors.** -/
theorem surjective_freeAbelianGroupToTensor :
    Function.Surjective (freeAbelianGroupToTensor k M N) := by
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul m n => exact ⟨FreeAbelianGroup.of (m, n), freeAbelianGroupToTensor_of k M N (m, n)⟩
  | add x y hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u + v, by rw [map_add, hu, hv]⟩

/-- **A pairing exhibits its target as the tensor product over `k`.** The additive extension of
a pairing of `M` and `N` to formal integral combinations of pairs is surjective, and its kernel
is exactly the subgroup of `k`-bilinearity relations; equivalently, the induced `k`-bilinear map
`M ⊗_k N ⟶ P` is bijective.

This is the shape in which the Künneth formula for Ext of [Stacks, Tag 0FXZ] enters the
construction of the complex of [Stacks, Tag 0G0A] in degree `q = 0`: `M` and `N` are the Hom
groups of the two families of factors, `P` is the Hom group between the external tensor
products, and the pairing is `(a, b) ↦ a ⊠ b`. Phrasing it through the free abelian group avoids
having to construct the `k`-bilinear map out of `M ⊗_k N`, which would need the bi-`k`-linearity
of `⊠` on morphisms; the two statements are equivalent. -/
structure IsTensorPairing {P : Type*} [AddCommGroup P]
    (p : FreeAbelianGroup (M × N) →+ P) : Prop where
  /-- Every element of `P` is a formal integral combination of pure values of the pairing. -/
  surjective : Function.Surjective p
  /-- A formal integral combination of pairs is annihilated by the pairing exactly when the
  `k`-bilinearity relations force it to be. -/
  ker_eq : p.ker = (freeAbelianGroupToTensor k M N).ker

end TensorPairing

end AlgebraicGeometry

end
