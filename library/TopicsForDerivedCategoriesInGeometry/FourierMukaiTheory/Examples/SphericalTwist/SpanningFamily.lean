/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.SphericalTwist.Family
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.SphericalTwist.Spanning

/-!
# Examples for the notions of the theorem on spherical twists

The theorem of Seidel and Thomas, `DCAG.Examples.SphericalTwist.isEquivalence_twist`, says that the
twist along a spherical object is an equivalence.  This file has examples for the notions of its
statement.

## Main definitions

* `DCAG.Examples.evaluationDataZero`: `EvaluationData` for the
  zero family (the zero functor).

## Main results

Each hypothesis-carrying notion is satisfiable on its own:

* `DCAG.Examples.exists_finset_forall_eq_sum_comp`: for every
  object `U`, the set `{𝟙 U}` spans `End(U)` over itself: the hypothesis of `exists_dual_family` for
  `F = U` (and the field `IsSphericalFamily.finite` in that case);
* `DCAG.Examples.isEquivalence_id_of_spanning`: the hypotheses of
  the spanning-family criterion `isEquivalence_of_spanning` hold for the identity functor and the
  family `E[n]` of shifts of an arbitrary object `E`.

## Implementation notes

No instance of all the hypotheses of `isEquivalence_twist` is built here.  A `d`-spherical object
`E` with `d ≠ 0` has `Hom(E, E[d]) ≠ 0` while every nonzero endomorphism of `E` is invertible.
In a semisimple triangulated category such as graded vector spaces over a field, an object with
this last property is a shift of the unit, and has no nonzero morphism to its `d`-th shift; so
the hypotheses of `isEquivalence_twist` (equivalently, `IsSphericalFamily`) have no instance
there.  An instance needs the bounded derived category of a non-semisimple abelian category
together with a functorial twist, which Mathlib does not provide ready-made.  The
structure sheaf of a curve of genus one is a spherical object with `d = 1` ([GL26, Section 11]).

## References

* [GL26] Section 11.

## Tags

spherical object, non-vacuity
-/

@[expose] public section

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open scoped ZeroObject

namespace DCAG.Examples

open DCAG.Examples.SphericalTwist

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- `{𝟙 U}` spans `End(U)` over `End(U)`: the hypothesis of `exists_dual_family` holds for
`F = U`. -/
theorem exists_finset_forall_eq_sum_comp (U : C) :
    ∃ s : Finset (U ⟶ U), ∀ b : U ⟶ U, ∃ c : (U ⟶ U) → (U ⟶ U), b = ∑ a ∈ s, c a ≫ a :=
  ⟨{𝟙 U}, fun b ↦ ⟨fun _ ↦ b, by simp⟩⟩

/-- Evaluation data for the zero family: `G = 0`. -/
noncomputable def evaluationDataZero [HasZeroObject C] :
    EvaluationData (fun _ : ℤ ↦ (0 : C)) where
  G := (Functor.const C).obj 0
  ev := 0
  coev _ _ := 0
  coev_comp _ _ _ _ := (isZero_zero C).eq_of_src _ _
  coev_ev _ _ _ := (isZero_zero C).eq_of_src _ _
  coev_natural _ _ _ := (isZero_zero C).eq_of_src _ _
  existsUnique_desc _ _ _ _ :=
    ⟨0, fun _ _ ↦ (isZero_zero C).eq_of_src _ _, fun _ _ ↦ (isZero_zero C).eq_of_src _ _⟩

end Preadditive

section Pretriangulated

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The hypotheses of `isEquivalence_of_spanning` hold for the identity functor and the family of
shifts of any object. -/
theorem isEquivalence_id_of_spanning (E : C) : (𝟭 C).IsEquivalence :=
  isEquivalence_of_spanning (fun n : ℤ ↦ E⟦n⟧)
    (fun n ↦ ⟨n + 1, ⟨((shiftFunctorAdd' C n 1 (n + 1) rfl).app E).symm⟩⟩)
    (fun n ↦ ⟨n - 1, ⟨((shiftFunctorAdd' C n (-1) (n - 1) (by lia)).app E).symm⟩⟩) (𝟭 C)
    (fun _ _ ↦ Function.bijective_id) (fun _ _ _ ↦ Function.bijective_id)
    (fun i ↦ ⟨i, ⟨Iso.refl _⟩⟩) (fun _ _ ↦ ⟨Iso.refl _⟩)

end Pretriangulated

end DCAG.Examples
