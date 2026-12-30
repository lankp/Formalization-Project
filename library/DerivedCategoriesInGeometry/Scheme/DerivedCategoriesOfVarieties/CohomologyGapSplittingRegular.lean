/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/CohomologyGapSplittingRegular.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.RingTheory.KrullDimension.Field
public import SchemeTheory.CohomologyOfSchemes.LocallyNoetherian.StructureSheafCoherent
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import SchemeTheory.Descent.SchemeProperty.Regular
public import Preliminaries.Tags.StacksAttribute
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.CohomologyGapSplitting
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.RegularExtVanishing.Basic

/-!
# The cohomology-gap splitting on a regular scheme, and its dimension-zero case

[Stacks, Tag 0FZ4] says: let `X` be a regular Noetherian scheme of dimension `d < ∞`, let
`K ∈ D^b_{Coh}(𝒪_X)` and `a ∈ ℤ`; if `H^i(K) = 0` for `a < i < a + d`, then
`K = τ^{≤ a} K ⊕ τ^{≥ a + d} K`.

The source's proof begins with `τ^{≤ a} K = τ^{≤ a + d - 1} K`, which holds for `d ≥ 1` but not
for `d = 0`, and the statement itself fails at `d = 0`: on the spectrum of a field, a regular
Noetherian scheme of dimension `0`, the structure sheaf placed in degree `a` satisfies the empty
gap condition, but both `τ^{≤ a}` and `τ^{≥ a}` keep its degree-`a` cohomology, so the claimed sum
would have `𝒪_X ⊕ 𝒪_X` where the complex has `𝒪_X`. This file proves that failure, and proves
the corrected statement: under exactly the source's hypotheses,
`K ≅ τ^{≤ a + d - 1} K ⊕ τ^{≥ a + d} K` for every `d`, and `K ≅ τ^{≤ a} K ⊕ τ^{≥ a + d} K` for
`0 < d`. The connecting morphism of the truncation triangle vanishes by [Stacks, Tag 0FZ3] (2),
`AlgebraicGeometry.separatedCohomologyHomVanishing`.

## Main results

* `AlgebraicGeometry.exists_iso_biprod_truncations_of_isRegular`: [Stacks, Tag 0FZ4], corrected
  at `d = 0`.

## Implementation notes

The structure sheaf is handled through a module `M : X.Modules` given with an isomorphism to
`SheafOfModules.unit X.ringCatSheaf`, rather than through `SheafOfModules.unit` itself: the
latter has type `SheafOfModules X.ringCatSheaf`, at which the biproduct and t-structure
instances of `X.Modules` are not found.

`HasDerivedCategory.standard` is made a local instance at high priority, so that every derived
category here, in the counterexample as in the corrected statement, is the one
`AlgebraicGeometry.exists_iso_biprod_truncations` is stated in; the imports also provide other
`HasDerivedCategory` instances on `X.Modules`.

## References

* [Stacks Project, Tag 0FZ4](https://stacks.math.columbia.edu/tag/0FZ4)
* [Stacks Project, Tag 0FZ3](https://stacks.math.columbia.edu/tag/0FZ3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
attribute [local instance] CategoryTheory.Limits.hasBinaryBiproducts_of_finite_biproducts

namespace AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard

/-- Let `X` be a regular Noetherian scheme of dimension `d < ∞`, let `K ∈ D^b_{Coh}(𝒪_X)` and
`a ∈ ℤ` with `H^i(K) = 0` for `a < i < a + d`. Then `K ≅ τ^{≤ a + d - 1} K ⊕ τ^{≥ a + d} K`, and
when `d ≥ 1` (where `τ^{≤ a + d - 1} K = τ^{≤ a} K`) `K ≅ τ^{≤ a} K ⊕ τ^{≥ a + d} K`, the
source's form. At `d = 0` the source's form is false
(`not_forall_nonempty_iso_biprod_truncLE_truncGE_of_dim_zero`), so the first conjunct is the
statement for every `d` and the second is the source's conclusion wherever it holds. The
connecting morphism of the truncation triangle vanishes by [Stacks, Tag 0FZ3] part (2). -/
@[stacks 0FZ4 "corrected statement, under exactly the source's hypotheses: the source's form
  `K = τ^{≤ a} K ⊕ τ^{≥ a + d} K` is false at `d = 0`
  (`not_forall_nonempty_iso_biprod_truncLE_truncGE_of_dim_zero`), so it is concluded for
  `0 < d`, together with the form `K = τ^{≤ a + d - 1} K ⊕ τ^{≥ a + d} K`, which holds for every
  `d` and agrees with the source's for `0 < d`"]
theorem exists_iso_biprod_truncations_of_isRegular (X : Scheme.{u}) [IsNoetherian X]
    (hX : IsRegular X) (d : ℕ) (hd : topologicalKrullDim X = (d : WithBot ℕ∞))
    (K : DerivedCategory X.Modules)
    (hKbdd : DerivedCategory.TStructure.t.bounded K)
    (hKcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj K).IsCoherent)
    (a : ℤ)
    (hgap : ∀ i : ℤ, a < i → i < a + (d : ℤ) →
      IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj K)) :
    Nonempty (K ≅ (DerivedCategory.TStructure.t.truncLE (a + (d : ℤ) - 1)).obj K ⊞
        (DerivedCategory.TStructure.t.truncGE (a + (d : ℤ))).obj K) ∧
      (0 < d → Nonempty (K ≅ (DerivedCategory.TStructure.t.truncLE a).obj K ⊞
        (DerivedCategory.TStructure.t.truncGE (a + (d : ℤ))).obj K)) :=
  ⟨exists_iso_biprod_truncLE_truncGE X hX d hd (separatedCohomologyHomVanishing X d) K hKbdd
      hKcoh a hgap,
    fun hd0 => exists_iso_biprod_truncations X hX d hd hd0 K hKbdd hKcoh a hgap⟩

end AlgebraicGeometry
