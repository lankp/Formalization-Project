/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/IsZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Zero objects of a derived category

An object of the derived category of an abelian category is zero if and only if its cohomology is
zero.

## Main results

* `DerivedCategory.isZero_iff_forall_isZero_homology`: the statement above.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ZeroObject

universe v u v' u'

/-- An object is zero if and only if the zero morphism from it to the zero object is an isomorphism.
-/
theorem CategoryTheory.Limits.isZero_iff_isIso_zero {D : Type u'} [Category.{v'} D]
    [HasZeroMorphisms D] [HasZeroObject D] (Y : D) : IsZero Y ↔ IsIso (0 : Y ⟶ 0) :=
  ⟨fun h ↦ h.isIso (isZero_zero D) _,
    fun _ ↦ IsZero.of_iso (isZero_zero D) (asIso (0 : Y ⟶ 0))⟩

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]

/-- An object of the derived category is zero if and only if all its cohomology objects are zero. -/
theorem isZero_iff_forall_isZero_homology (X : DerivedCategory C) :
    IsZero X ↔ ∀ n : ℤ, IsZero ((homologyFunctor C n).obj X) := by
  rw [isZero_iff_isIso_zero, isIso_iff]
  refine forall_congr' fun n ↦ ?_
  rw [(homologyFunctor C n).map_zero]
  have hZ : IsZero ((homologyFunctor C n).obj (0 : DerivedCategory C)) :=
    (homologyFunctor C n).map_isZero (isZero_zero _)
  exact ⟨fun _ ↦ IsZero.of_iso hZ (asIso (0 : (homologyFunctor C n).obj X ⟶ _)),
    fun h ↦ h.isIso hZ 0⟩

end DerivedCategory
