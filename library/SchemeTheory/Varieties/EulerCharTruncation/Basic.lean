/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EulerCharTruncation/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.AlgebraicCurves.VanishingResults.DualizingExtension
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.Varieties.Curve.Degree

/-!
# The Euler characteristic of a sheaf with cohomology only in degrees zero and one

The Euler characteristic of a sheaf whose cohomology vanishes from degree two on is `h⁰ - h¹`. On a
scheme proper of dimension at most one over a field this gives a formula for the degree of an
invertible sheaf.

## Main results

* `AlgebraicGeometry.finsum_alternating_finrank_cohomologyOverField_eq_sub_of_isZero`: the
  alternating sum of the dimensions of the cohomology is `h⁰ - h¹`.
* `AlgebraicGeometry.invertibleCurveDegree_eq_finrank_sub`: the degree of an invertible sheaf `ℒ`
  is `(h⁰(ℒ) - h¹(ℒ)) - (h⁰(𝒪_X) - h¹(𝒪_X))`.

## References

* [Stacks Project, Tag 0BEJ](https://stacks.math.columbia.edu/tag/0BEJ)
* [Stacks Project, Tag 0AYR](https://stacks.math.columbia.edu/tag/0AYR)
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- Let `ℱ` be a module on a scheme `X` over a field `k` with `Hᵐ(X, ℱ) = 0` for every `m ≥ 2`. Then
`∑ₘ (-1)ᵐ dim_k Hᵐ(X, ℱ) = dim_k H⁰(X, ℱ) - dim_k H¹(X, ℱ)`. -/
theorem finsum_alternating_finrank_cohomologyOverField_eq_sub_of_isZero (F : X.Modules)
    (hvan : ∀ m, 2 ≤ m → IsZero (cohomologyOverField k f F m)) :
    (∑ᶠ m : ℕ, (-1 : ℤ) ^ m * (Module.finrank k (cohomologyOverField k f F m) : ℤ)) =
      (Module.finrank k (cohomologyOverField k f F 0) : ℤ) -
        (Module.finrank k (cohomologyOverField k f F 1) : ℤ) := by
  have hz : ∀ m, 2 ≤ m → Module.finrank k (cohomologyOverField k f F m) = 0 := fun m hm ↦
    have := ModuleCat.subsingleton_of_isZero (hvan m hm)
    Module.finrank_zero_of_subsingleton
  rw [finsum_eq_sum_of_support_subset
    (f := fun m : ℕ ↦ (-1 : ℤ) ^ m * (Module.finrank k (cohomologyOverField k f F m) : ℤ))
    (s := Finset.range 2) fun m hm ↦ ?_]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    ring
  · by_contra hn
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hn
    simp [hz m hn] at hm

/-- Let `ℒ` be an invertible sheaf on a scheme `X` proper of dimension at most one over a field.
Then `deg(ℒ) = (h⁰(ℒ) - h¹(ℒ)) - (h⁰(𝒪_X) - h¹(𝒪_X))`, where `hⁱ` is the dimension of `Hⁱ` over the
field. -/
theorem invertibleCurveDegree_eq_finrank_sub [IsProper f] (hdim : topologicalKrullDim X ≤ 1)
    (L : X.Modules) [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    invertibleCurveDegree k f hdim L =
      ((Module.finrank k (cohomologyOverField k f L 0) : ℤ) -
          (Module.finrank k (cohomologyOverField k f L 1) : ℤ)) -
        ((Module.finrank k
              (cohomologyOverField k f (SheafOfModules.unit X.ringCatSheaf) 0) : ℤ) -
          (Module.finrank k
            (cohomologyOverField k f (SheafOfModules.unit X.ringCatSheaf) 1) : ℤ)) := by
  have hvan (F : X.Modules) (m : ℕ) (hm : 2 ≤ m) : IsZero (cohomologyOverField k f F m) :=
    isZero_cohomologyOverField_of_topologicalKrullDim_le k f F (d := 1) hdim hm
  exact congrArg₂ (· - ·)
    (finsum_alternating_finrank_cohomologyOverField_eq_sub_of_isZero k f L (hvan L))
    (finsum_alternating_finrank_cohomologyOverField_eq_sub_of_isZero k f _ (hvan _))

end AlgebraicGeometry
