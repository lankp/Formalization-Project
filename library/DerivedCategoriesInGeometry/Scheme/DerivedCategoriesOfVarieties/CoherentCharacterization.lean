/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/CoherentCharacterization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TotalExtDimensionOverAField
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Perfect.BeilinsonCoherentCharacterization
import Preliminaries.Tags.StacksAttribute

/-!
# Characterizing coherent modules on a scheme proper over a field

Let `X` be a scheme proper over a field `k` and let `K` be an object of `D_QCoh(𝒪_X)`.
[Stacks, Tag 0FYD] asserts that the following are *equivalent*:

1. `K` is in `D^b_Coh(𝒪_X)`, and
2. `∑_{i ∈ ℤ} dim_k Ext^i_X(E, K)` is finite for every perfect object `E` of `D(𝒪_X)`.

This file proves the implication (1) ⇒ (2) along the source's route, through
[Stacks, Tag 0FYC], with that tag's two inputs as arguments. The tag itself — both implications,
with no hypothesis beyond `X` proper over `k` and `K` in `D_QCoh(𝒪_X)` — is
`CoherentCharacterizationConverse.derivedCategoryBBounded_iff_cardinalSum_rank_ext_lt_aleph0`
of `StacksFrontier/AlgebraicGeometry/DerivedVarieties/CoherentCharacterizationConverse.lean`; the
implication (1) ⇒ (2) with both inputs proved is
`cardinalSum_rank_ext_lt_aleph0_of_derivedCategoryBBounded'` of
`Scheme/DerivedCategoriesOfVarieties/CoherentCharacterizationFiniteExt.lean`.

The sum in (2) is the cardinal sum `Cardinal.sum` of the `k`-ranks of the `Ext` modules over the
whole of `ℤ`, and "finite" is `< ℵ₀`; so (2) is the finiteness of the *total* dimension, not the
weaker statement that each `Ext^i_X(E, K)` is finite-dimensional.

## Main results

All four live in the namespace
`DCAG.AlgebraicGeometry.DerivedVarieties.CoherentCharacterization`.

* `lt_aleph0_cardinalSum_iff`: a cardinal sum is finite exactly when every summand is finite and
  only finitely many summands are nonzero.
* `cardinalSum_rank_ext_lt_aleph0_iff_hasFiniteTotalExt`: finiteness of
  `∑_{i ∈ ℤ} dim_k Ext^i_X(E, K)` is the library's `HasFiniteTotalExt`, that is, condition (3) of
  [Stacks, Tag 0FYB] read at a single `E`.

## Implementation notes

**The two hypotheses that (1) ⇒ (2) carries are inherited, not introduced here.** They come from
the attribute of this library's [Stacks, Tag 0FYC], namely
`DCAG.AlgebraicGeometry.ProperSupportCoherent.cardinalSum_rank_ext_lt_aleph0`, which takes them
as arguments:

* `hExtFinite`: each `Ext^i_X(E, K)` is a finite `k`-module. This is [Stacks, Tag 0D0D], which
  the library now carries in full, as
  `DCAG.AlgebraicGeometry.ProperSupportCoherent.moduleFinite_ext_of_proper` of
  `Scheme/DerivedCategoriesOfSchemes/ExtFinitenessUnconditional.lean`; the
  hypothesis is inherited from this library's [Stacks, Tag 0FYC] and is dischargeable there.
* `D`: the dual perfect complex `E^∨` of [Stacks, Tag 08DQ], carried as the data
  `DCAG.DerivedQCoh.DualPerfectComplexData` because there is no absolute derived internal hom
  on `D(𝒪_X)` in this library.

Both are hypotheses *on a perfect object `E`*, so they are quantified over `E` here, 0FYD's
condition (2) being a statement about every perfect `E` whereas [Stacks, Tag 0FYC] is a statement
about one. Neither hypothesis asserts (2): `hExtFinite` is finiteness of the individual summands,
which leaves the number of nonzero degrees unbounded, and `D` is a complex together with three of
its properties.

**The converse (2) ⇒ (1)** is proved in
`StacksFrontier/AlgebraicGeometry/DerivedVarieties/CoherentCharacterizationConverse.lean`, through
[Stacks, Tags 0CSJ, 09IQ and 0CSK] and the exceptional sequence on `ℙᵐ_k`; that file also states
the equivalence.

**Spellings.** All of them are the library's and none is introduced here. `D^b_Coh(𝒪_X)` is
`DerivedCategoryB.derivedCategoryBBounded` at the coherence predicate; `Ext^i_X(E, K)` is
`DerivedCategory.Ext`, that is `Hom_{D(𝒪_X)}(E, K⟦i⟧)`; perfectness is
`DCAG.Cohomology.PerfectComplexes.IsPerfect`; "proper over a field" is `IsProper` on the
structure morphism of an object of `Over (Spec k)`; the `k`-module structure in which `dim_k` is
taken is `AlgebraicGeometry.modulesLinear`, induced by that structure morphism; and the
conjunction form of the finiteness condition is
`DCAG.AlgebraicGeometry.BeilinsonCoherentCharacterization.HasFiniteTotalExt`. `RΓ(X, -)` enters
as a functor together with the structure morphism carrying the right-derived-functor instance,
exactly as in [Stacks, Tag 0FYC]; that is a device for model independence and not a hypothesis on
the geometry. The derived category is the standard model, at the priority used by
[Stacks, Tag 0FYC], since that is the model its input [Stacks, Tag 09M4] is baked at.

## References

* [Stacks Project, Tag 0FYD](https://stacks.math.columbia.edu/tag/0FYD)
* [Stacks Project, Tag 0FYC](https://stacks.math.columbia.edu/tag/0FYC)
* [Stacks Project, Tag 0FYB](https://stacks.math.columbia.edu/tag/0FYB)
* [Stacks Project, Tag 0GET](https://stacks.math.columbia.edu/tag/0GET)
* [Stacks Project, Tag 0DI1](https://stacks.math.columbia.edu/tag/0DI1)
* [Stacks Project, Tag 0D0D](https://stacks.math.columbia.edu/tag/0D0D)
* [Stacks Project, Tag 08DQ](https://stacks.math.columbia.edu/tag/08DQ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open DCAG.Cohomology (sectionsFunctor)

universe v u

namespace DCAG.AlgebraicGeometry.DerivedVarieties.CoherentCharacterization

attribute [local instance 100000] HasDerivedCategory.standard

/-- The canonical `k`-linear structure on `𝒪_X`-modules for a scheme `X` over `Spec k`, induced
by the structure morphism. It is `AlgebraicGeometry.modulesLinear`, the structure in which the
dimensions below are taken, and it is installed locally because it depends on that morphism. -/
local instance linearModulesOverTheField {k : Type u} [Field k]
    (X : Over (Spec (CommRingCat.of k))) : Linear k X.left.Modules :=
  AlgebraicGeometry.modulesLinear k X

/-! ### Finiteness of a cardinal sum -/

/-- **A cardinal sum is finite exactly when every summand is finite and only finitely many
summands are nonzero.**

The implication from right to left is
`DCAG.AlgebraicGeometry.ProperSupportCoherent.lt_aleph0_cardinalSum`. For the other, each
summand is bounded by the sum, and picking an element of each nonzero summand embeds the support
into the disjoint union, which is finite. -/
theorem lt_aleph0_cardinalSum_iff {ι : Type u} {f : ι → Cardinal.{max u v}} :
    Cardinal.sum f < Cardinal.aleph0 ↔
      ((∀ i, f i < Cardinal.aleph0) ∧ {i | f i ≠ 0}.Finite) := by
  refine ⟨fun h => ⟨fun i => lt_of_le_of_lt (Cardinal.le_sum f i) h, ?_⟩,
    fun h => ProperSupportCoherent.lt_aleph0_cardinalSum h.2 h.1⟩
  have hmk : Cardinal.sum f = Cardinal.mk (Σ i, (f i).out) := rfl
  rw [hmk, Cardinal.lt_aleph0_iff_finite] at h
  have hne : ∀ i, f i ≠ 0 → Nonempty (f i).out := by
    intro i hi
    rw [← not_isEmpty_iff, ← Cardinal.mk_eq_zero_iff, Cardinal.mk_out]
    exact hi
  rw [← Set.finite_coe_iff]
  refine Finite.of_injective
    (fun i : ↑{i : ι | f i ≠ 0} => (⟨i.1, (hne i.1 i.2).some⟩ : Σ i, (f i).out)) ?_
  intro a b hab
  exact Subtype.ext (congrArg Sigma.fst hab)

/-! ### The two spellings of condition (2) -/

section Conditions

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- **Finiteness of `∑_{i ∈ ℤ} dim_k Ext^i_X(E, K)` is the library's `HasFiniteTotalExt`.** The
sum of cardinals is `< ℵ₀` exactly when every `Ext^i_X(E, K)` is a finite `k`-module and only
finitely many of them are nonzero, which is
`DCAG.AlgebraicGeometry.BeilinsonCoherentCharacterization.HasFiniteTotalExt`, that is,
condition (3) of [Stacks, Tag 0FYB] read at a single perfect object.

A finite `k`-module is one of finite rank, and a module has rank zero exactly when it is
subsingleton, so the two conjuncts match the two conjuncts of `lt_aleph0_cardinalSum_iff`. -/
theorem cardinalSum_rank_ext_lt_aleph0_iff_hasFiniteTotalExt
    (E K : DerivedCategory X.left.Modules) :
    Cardinal.sum (fun n : ℤ => Module.rank k (DerivedCategory.Ext E K n)) < Cardinal.aleph0 ↔
      BeilinsonCoherentCharacterization.HasFiniteTotalExt k X E K := by
  rw [lt_aleph0_cardinalSum_iff]
  simp only [Module.rank_lt_aleph0_iff, ne_eq, rank_zero_iff]
  rfl

end Conditions

end DCAG.AlgebraicGeometry.DerivedVarieties.CoherentCharacterization

end
