/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/StrictTransform/Support.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import SchemeTheory.Divisors.AlgebraicGeometry.StrictTransform.Basic

/-!
# The support of a strict transform

Let `f : X ⟶ S` and `b : S' ⟶ S` be morphisms of schemes and `E` an ideal sheaf on `S'`. The strict
transform of `X` is the closure in `X ×_S S'` of the complement of the inverse image of the support
of `E`.

## Main results

* `DCAG.StrictTransform.support_ideal`

## References

* [Stacks Project, Tag 080D](https://stacks.math.columbia.edu/tag/080D)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.StrictTransform

variable {X S S' : Scheme.{u}} (f : X ⟶ S) (b : S' ⟶ S) (E : S'.IdealSheafData)
  [QuasiCompact (exceptionalComplement f b E).ι]

/-- The strict transform of `X` is the closure of the complement of the inverse image of the support
of `E`. -/
theorem support_ideal :
    ((ideal f b E).support : Set (baseChange f b)) =
      closure ((exceptionalPreimage f b E)ᶜ) := by
  rw [ideal_eq_ker_ι, Scheme.Hom.support_ker, Scheme.Opens.range_ι, exceptionalPreimage_eq_compl,
    compl_compl]

/-- A point outside the inverse image of the support of `E` lies in the strict transform. -/
theorem mem_support_ideal_of_notMem_exceptionalPreimage {x : baseChange f b}
    (hx : x ∉ exceptionalPreimage f b E) :
    x ∈ ((ideal f b E).support : Set (baseChange f b)) := by
  rw [support_ideal]
  exact subset_closure hx

/-- The strict transform is contained in the closure of the complement of the inverse image of the
support of `E`. -/
theorem support_ideal_subset_closure_compl_exceptionalPreimage :
    ((ideal f b E).support : Set (baseChange f b)) ⊆
      closure ((exceptionalPreimage f b E)ᶜ) :=
  (support_ideal f b E).le

end DCAG.StrictTransform

end
