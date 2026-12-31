/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Meromorphic/BasicOpenVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Divisors.Meromorphic.TotalQuotientFraction

/-!
# Regular functions as meromorphic functions

## Main results

* `AlgebraicGeometry.toTotalQuotientSheaf_app_injective`: the map from the structure sheaf to the
  sheaf of meromorphic functions is injective on sections.

## References

* [Stacks Project, Tag 08I7](https://stacks.math.columbia.edu/tag/08I7)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The canonical map from the structure sheaf to the sheaf of total quotient rings is
injective on sections over every open. -/
theorem toTotalQuotientSheaf_app_injective (X : Scheme.{u}) (U : X.Opens) :
    Function.Injective ((X.toTotalQuotientSheaf.hom.app (op U)).hom) :=
  DCAG.SheafifyMono.injective_toTotalQuotientSheaf_app X.sheaf U

end AlgebraicGeometry
