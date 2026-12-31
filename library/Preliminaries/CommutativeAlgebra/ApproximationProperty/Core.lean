/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/ApproximationProperty/Core.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# The localization at the zero ideal

`isRegularLocalRing_localization_of_eq_bot`: if the zero ideal is prime, then the localization at it
is a regular local ring.

## References

* [C. Rotthaus, *Rings with approximation property*, Math. Ann. 287 (1990), 455–466][Rotthaus]
* [Stacks Project, Tag 07PJ](https://stacks.math.columbia.edu/tag/07PJ)
-/

@[expose] public section

open IsLocalRing

universe u

namespace DCAG.ApproximationProperty

/-- The local ring of a commutative ring at the prime `⊥` (when it is prime) is regular: it is a
field. -/
theorem isRegularLocalRing_localization_of_eq_bot {A : Type u} [CommRing A] (P : Ideal A)
    [P.IsPrime] (hP : P = ⊥) : IsRegularLocalRing (Localization.AtPrime P) := by
  have hmax : maximalIdeal (Localization.AtPrime P) = ⊥ := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact (congrArg (Ideal.map _) hP).trans Ideal.map_bot
  have hfield : IsField (Localization.AtPrime P) := (isField_iff_maximalIdeal_eq).2 hmax
  let := hfield.toField
  infer_instance

end DCAG.ApproximationProperty
