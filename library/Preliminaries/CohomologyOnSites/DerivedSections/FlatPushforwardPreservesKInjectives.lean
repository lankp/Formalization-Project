/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedSections/
FlatPushforwardPreservesKInjectives.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# K-injective complexes in terms of the homotopy category

A complex `I` is K-injective if every morphism from an acyclic complex to `I` in the homotopy
category is zero.

## Main definitions

* `IsKInjectiveHomotopyCategory`: this property.

## References

* [Stacks Project, Tag 070G](https://stacks.math.columbia.edu/tag/070G)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The property of a complex `I` that every morphism from an acyclic complex to `I` in the homotopy
category is zero. It is equivalent to `CochainComplex.IsKInjective`. -/
def IsKInjectiveHomotopyCategory (I : CochainComplex A ℤ) : Prop :=
  ∀ (M : CochainComplex A ℤ), M.Acyclic →
    ∀ (f : (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj M ⟶
           (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I), f = 0

end
