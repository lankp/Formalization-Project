/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/DerivedCompletionRinged/Products.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.AlgebraicAndFormalGeometry.DerivedCompletionRinged.Basic
public import Preliminaries.MoreOnAlgebra.DerivedCategory.KInjectiveProducts
public import Preliminaries.CohomologyOnSites.Slice.RestrictionOfComplexes
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation

/-!
# The derived-completeness predicate on a ringed site is inhabited

`AlgebraicGeometry.RingedSite.IsDerivedComplete` ([Stacks, Tag 0999]) asks, besides the
condition `T(K|_U, f) = 0`, for additivity and exactness of restriction to the slice site and for
countable products in the derived category of sheaves of modules on that slice site. The
countable products are supplied by
`DCAG.KInjectiveProducts.hasProductsOfShape_derivedCategory_sheafOfModules`, with no exactness
hypothesis on the countable products of sheaves of modules, and every zero object of `D(𝒪)` is
derived complete along every ideal sheaf. So the predicate is inhabited.

## Main results

* `AlgebraicGeometry.RingedSite.hasProductsOfShape_nat_derivedCategory_over` — the countable
  products of the derived category over a slice site, in the spelling the Tag 0999 predicate
  asks for.

## Implementation notes

The statements are at `HasDerivedCategory.standard`, the model at which `IsDerivedComplete` is
defined.

The coefficient universe of the ringed site is taken to be `max u v`, as in [Stacks, Tag 099F]
itself. At a general coefficient universe `r` the ambient `Abelian (SheafOfModules 𝒪)` instance
is not found, because the one available is stated at the module universe `max u v r w`.

No `@[stacks]` attribute is attached. Tag 0999 is already carried by the predicate itself, and
Tag 099F is not proved here.

## References

* [Stacks Project, Tag 0999](https://stacks.math.columbia.edu/tag/0999)
* [Stacks Project, Tag 099F](https://stacks.math.columbia.edu/tag/099F)
* [Stacks Project, Tag 0BK6](https://stacks.math.columbia.edu/tag/0BK6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped IsMulCommutative

attribute [local instance] HasDerivedCategory.standard

universe u v w

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, v, max u v}) (U : X.C)

/-- Countable products in the derived category of sheaves of modules on the slice site of a
ringed site at an object. -/
theorem hasProductsOfShape_nat_derivedCategory_over :
    HasProductsOfShape ℕ
      (DerivedCategory
        (SheafOfModules.{max u v w} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U))) :=
  DCAG.KInjectiveProducts.hasProductsOfShape_derivedCategory_sheafOfModules _

end AlgebraicGeometry.RingedSite

end
