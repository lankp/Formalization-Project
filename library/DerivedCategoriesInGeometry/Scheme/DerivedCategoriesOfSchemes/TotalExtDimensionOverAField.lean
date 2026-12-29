/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperSupportCoherent/TotalExtDimensionOverAField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectHomVanishingWindow
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.PerfectBoundedCoherent
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Basic

/-!
# The total dimension of the Ext groups on a scheme proper over a field

Let `X` be a scheme proper over a field `k`, let `K` be an object of `D^b_Coh(𝒪_X)` and let `E`
be a perfect object of `D(𝒪_X)`. [Stacks, Tag 0FYC] asserts that

`∑_{i ∈ ℤ} dim_k Ext^i_X(E, K) < ∞`.

The sum is the cardinal sum `Cardinal.sum` of the `k`-ranks of the Ext modules over the whole of
`ℤ`, and `< ∞` is `< ℵ₀`; so the assertion is the finiteness of the *total* dimension, which
splits into two independent halves: every `Ext^i_X(E, K)` is a finite-dimensional `k`-vector
space, and only finitely many of them are nonzero.

The second half is proved here from [Stacks, Tag 09M4] and [Stacks, Tag 0FXU]. The first half is
[Stacks, Tag 0D0D]; in this file it is the named hypothesis `hExtFinite`, and the dual complex of
[Stacks, Tag 08DQ] is the datum `D`. Both are discharged in
`StacksFrontier/AlgebraicGeometry/ProperSupportCoherent/TotalExtDimensionOverAFieldGeneral.lean`,
which proves [Stacks, Tag 0FYC] as `cardinalSum_rank_ext_lt_aleph0_of_isProper`.

The `k`-module structure is the canonical one of `AlgebraicGeometry.modulesLinear`, induced by the
structure morphism `X ⟶ Spec k`; this is the structure the tag's `dim_k` refers to, and it is
installed as a local instance below because it depends on that morphism.

## Main results

* `DCAG.AlgebraicGeometry.ProperSupportCoherent.lt_aleph0_cardinalSum`: a sum of cardinals is
  finite when every summand is finite and only finitely many summands are nonzero.
* `DCAG.AlgebraicGeometry.ProperSupportCoherent.isNoetherian_of_isProper_over_field`: a scheme
  proper over a field is Noetherian.

## Implementation notes

**The proof.** The source proves the tag by combining [Stacks, Tag 0D0D] (each
`Ext^i_X(E, K)` is a finite `k`-module, `E` lying in `D^-_Coh(𝒪_X)` because it is perfect) with
[Stacks, Tag 09M4] (the Ext modules vanish in all but finitely many degrees). That is exactly the
split used here. For the second factor, [Stacks, Tag 0FXU] puts the perfect object `E` in
`D^b_Coh(𝒪_X)`, which supplies the upper cohomological bound that [Stacks, Tag 09M4] needs, and
boundedness of `K` together with quasi-coherence of its cohomology sheaves — coherent modules
being quasi-coherent, [Stacks, Tag 01BW] — supplies the rest. Properness over a field makes `X`
Noetherian, which is the hypothesis of [Stacks, Tag 0FXU]: `X ⟶ Spec k` is locally of finite type
and quasi-compact, and `Spec k` is Noetherian and compact.

**What is carried as a hypothesis.** The main theorem of this file takes two inputs as
hypotheses; both are theorems or constructions of this library, and the hypothesis-free form is
`cardinalSum_rank_ext_lt_aleph0_of_isProper`.

`hExtFinite` is finite-dimensionality of each `Ext^i_X(E, K)` over `k`, which is
[Stacks, Tag 0D0D]. That tag is now a theorem of this library,
`DCAG.AlgebraicGeometry.ProperSupportCoherent.moduleFinite_ext_of_proper` of
`Scheme/DerivedCategoriesOfSchemes/ExtFinitenessUnconditional.lean`, so the
hypothesis is dischargeable: a field is Noetherian, `K` is bounded with coherent cohomology and a
perfect `E` lies in `D^b_Coh(𝒪_X)` by [Stacks, Tag 0FXU].

`D` is the dual perfect complex of [Stacks, Tag 08DQ], in the form
`DCAG.DerivedQCoh.DualPerfectComplexData` in which [Stacks, Tag 09M4] is stated in this
library. The library builds such data from the derived dual `DCAG.SheafOfModules.derivedDual`
(see
`Scheme/DerivedCategoriesOfSchemes/PerfectHomVanishingWindowGeneral.lean`).

**Spellings.** `RΓ(X, -)` enters as a pair of a functor and its structure morphism carrying the
right-derived-functor instance, exactly as in
`Scheme/DerivedCategoriesOfSchemes/PerfectHomVanishingWindow.lean`, so the statements
hold for every model of it; this is a device for model-independence and not a hypothesis on the
geometry. `Ext^i_X(E, K)` is `DerivedCategory.Ext`, that is `Hom_{D(𝒪_X)}(E, K⟦i⟧)`, and
`D^b_Coh(𝒪_X)` is `DerivedCategoryB.derivedCategoryBBounded` at the coherence predicate, as in
the rest of this directory. Perfectness is
`DCAG.Cohomology.PerfectComplexes.IsPerfect`, the predicate [Stacks, Tag 09M4] is stated at.
The derived category is the standard model `CategoryTheory.HasDerivedCategory.standard`, at the
priority used in
`Scheme/DerivedCategoriesOfSchemes/PerfectHomVanishingWindow.lean`,
since that is the model [Stacks, Tag 09M4] is baked at here.

## References

* [Stacks Project, Tag 0FYC](https://stacks.math.columbia.edu/tag/0FYC)
* [Stacks Project, Tag 0D0D](https://stacks.math.columbia.edu/tag/0D0D)
* [Stacks Project, Tag 09M4](https://stacks.math.columbia.edu/tag/09M4)
* [Stacks Project, Tag 0FXU](https://stacks.math.columbia.edu/tag/0FXU)
* [Stacks Project, Tag 08DQ](https://stacks.math.columbia.edu/tag/08DQ)
* [Stacks Project, Tag 01BW](https://stacks.math.columbia.edu/tag/01BW)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open DCAG.Cohomology (sectionsFunctor)

universe v u

namespace DCAG.AlgebraicGeometry.ProperSupportCoherent

attribute [local instance 100000] HasDerivedCategory.standard

/-! ### Cardinal sums with finite support -/

/-- **A cardinal sum with finitely many nonzero, individually finite summands is finite.** The
sum is the cardinality of the disjoint union of the summands; only the summands indexed by the
support contribute, and that is a finite union of finite types. -/
theorem lt_aleph0_cardinalSum {ι : Type*} {f : ι → Cardinal.{v}}
    (hsupp : {i | f i ≠ 0}.Finite) (hf : ∀ i, f i < Cardinal.aleph0) :
    Cardinal.sum f < Cardinal.aleph0 := by
  have hmk : Cardinal.sum f = Cardinal.mk (Σ i, (f i).out) := rfl
  have hne : ∀ i, (f i).out → f i ≠ 0 := fun i x h0 =>
    (Cardinal.mk_eq_zero_iff.1 (by rw [Cardinal.mk_out]; exact h0)).elim x
  have : Finite {i // f i ≠ 0} := Set.Finite.to_subtype hsupp
  have : ∀ i, Finite (f i).out := fun i =>
    Cardinal.lt_aleph0_iff_finite.1 (by rw [Cardinal.mk_out]; exact hf i)
  rw [hmk, Cardinal.lt_aleph0_iff_finite]
  exact Finite.of_equiv _
    (Equiv.sigmaSubtypeEquivOfSubset (fun i => (f i).out) (fun i => f i ≠ 0) hne)

/-! ### The canonical linear structure over the base field -/

/-- The canonical `k`-linear structure on `𝒪_X`-modules for a scheme `X` over `Spec k`, induced
by the structure morphism. It is `AlgebraicGeometry.modulesLinear`, and is the structure in which
the dimensions below are taken. -/
local instance linearModulesOfOverField {k : Type u} [Field k] (X : Over (Spec (.of k))) :
    Linear k X.left.Modules :=
  AlgebraicGeometry.modulesLinear k X

/-! ### Properness over a field -/

/-- **A scheme proper over a field is Noetherian.** The structure morphism is locally of finite
type, so `X` is locally Noetherian, and it is quasi-compact over the compact space `Spec k`, so
`X` is compact. -/
theorem isNoetherian_of_isProper_over_field {k : Type u} [Field k]
    (X : Over (Spec (.of k))) [IsProper X.hom] : IsNoetherian X.left := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  exact AlgebraicGeometry.IsNoetherian.mk

end DCAG.AlgebraicGeometry.ProperSupportCoherent

end
