/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Smooth/RegularStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.RegularRing.Defs
public import SchemeTheory.Varieties.Smooth.Regular
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Regularity of the local rings of a scheme smooth over a field

The local rings of a scheme smooth over a field are regular.

## Main results

* `AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth_over_field`: the statement above.

## References

* [Stacks Project, Tag 056S](https://stacks.math.columbia.edu/tag/056S)
* [Stacks Project, Tag 02IS](https://stacks.math.columbia.edu/tag/02IS)
* [Stacks Project, Tag 00OD](https://stacks.math.columbia.edu/tag/00OD)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The local rings of a scheme smooth over a field are regular local rings. -/
@[sga "1 II 5.3" "special case"]
theorem isRegularLocalRing_stalk_of_smooth_over_field
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [Smooth f] (x : X) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  obtain ⟨U, hxU, hU⟩ := isRegular_of_smooth_over_field f x
  have : IsRegularRing Γ(X, U) := hU
  let : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal :=
    U.2.isLocalization_stalk ⟨x, hxU⟩
  exact IsRegularRing.isRegularLocalRing_of_isLocalization
    (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal (X.presheaf.stalk x)

end AlgebraicGeometry
