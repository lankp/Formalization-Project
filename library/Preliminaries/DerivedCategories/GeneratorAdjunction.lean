/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/GeneratorAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Retract
public import Preliminaries.DerivedCategories.BrownRepresentability
public import Preliminaries.DerivedCategories.Generators
public import Preliminaries.DerivedCategories.BrownRepresentability

/-!
# Weak generators and direct summands

Let `C` be a preadditive category with a shift by `ℤ`. An object is a *weak generator* if an object
that receives no nonzero morphism from its shifts is zero. An object that has a weak generator as a
direct summand is one: a morphism from a shift of the summand is a restriction of one from the shift
of the whole.

## Main results

* `CategoryTheory.ObjectProperty.rightOrthogonal_shiftClosure_singleton_of_retract`: right
  orthogonality to the shifts of an object passes to a retract of that object.
* `CategoryTheory.ObjectProperty.isWeakTriangulatedGenerator_of_retract`: an object with a weak
  generator as a direct summand is a weak generator.

## Implementation notes

A direct summand is a `CategoryTheory.Retract`. The statements use no triangles.

## References

* [Stacks Project, Tag 09SJ](https://stacks.math.columbia.edu/tag/09SJ)
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.ObjectProperty

/-! ### Direct summands -/

section Retracts

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]

/-- **Right orthogonality to the shifts of an object passes to a retract of it.** If `P` is a
retract of `Q` and every morphism from a shift of `Q` to `K` vanishes, then so does every
morphism from a shift of `P`: the shift functor carries the retract `P ⟶ Q ⟶ P` to a retract
`P⟦a⟧ ⟶ Q⟦a⟧ ⟶ P⟦a⟧`, so a morphism `P⟦a⟧ ⟶ K` factors through `Q⟦a⟧`. -/
theorem rightOrthogonal_shiftClosure_singleton_of_retract {P Q : C} (h : Retract P Q) {K : C}
    (hK : ((singleton Q).shiftClosure ℤ).rightOrthogonal K) :
    ((singleton P).shiftClosure ℤ).rightOrthogonal K := by
  rw [rightOrthogonal_shiftClosure_ofObj_iff] at hK ⊢
  intro _ a f
  rw [show f = (shiftFunctor C a).map h.i ≫ ((shiftFunctor C a).map h.r ≫ f) by
        rw [← Category.assoc, ← Functor.map_comp, h.retract, Functor.map_id, Category.id_comp],
    hK () a ((shiftFunctor C a).map h.r ≫ f), comp_zero]

/-- **An object with a weak generator as a direct summand is a weak generator.** An object right
orthogonal to the shifts of `Q` is right orthogonal to the shifts of its retract `P`, hence
zero. -/
theorem isWeakTriangulatedGenerator_of_retract {P Q : C} (h : Retract P Q)
    (hP : (singleton P).IsWeakTriangulatedGenerator) :
    (singleton Q).IsWeakTriangulatedGenerator :=
  fun _ hK => hP _ (rightOrthogonal_shiftClosure_singleton_of_retract h hK)

end Retracts

end CategoryTheory.ObjectProperty

end
