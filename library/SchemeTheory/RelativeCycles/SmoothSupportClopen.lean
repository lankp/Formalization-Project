/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/RelativeCycles/SmoothSupportClopen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.NormalConnectedIntegral

/-!
# Connected smooth schemes over a field

## Main results

* `DCAG.Chow.isIntegral_of_connectedSpace_of_smooth`: a connected scheme that is smooth over a field
  is integral.

## References

* [Stacks Project, Tag 033N](https://stacks.math.columbia.edu/tag/033N)
* [Stacks Project, Tag 056S](https://stacks.math.columbia.edu/tag/056S)
* [Stacks Project, Tag 0H5B](https://stacks.math.columbia.edu/tag/0H5B)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.Chow

/-- A connected scheme that is smooth over a field is integral. See [Stacks Project, Tags 056S and
033N]. -/
@[ega "IV 19.7.5" "special case"]
theorem isIntegral_of_connectedSpace_of_smooth {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [Smooth p] [ConnectedSpace Y] : IsIntegral Y :=
  have : LocallyOfFiniteType p := inferInstance
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field p)
  isIntegral_of_isNormal_of_connectedSpace Y

end DCAG.Chow
