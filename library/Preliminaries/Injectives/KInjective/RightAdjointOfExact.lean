/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Injectives/KInjective/RightAdjointOfExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Preliminaries.CohomologyOnSites.DerivedSections.FlatPushforwardPreservesKInjectives

/-!
# K-injectivity in terms of the homotopy category

A complex `I` is K-injective if and only if every morphism from an acyclic complex to `I` in the
homotopy category is zero.

## Main results

* `DCAG.Injectives.isKInjectiveHomotopyCategory_iff_isKInjective`: this equivalence.

## References

* [Stacks Project, Tag 070G](https://stacks.math.columbia.edu/tag/070G)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u v₁ v₂ u₁ u₂

namespace DCAG.Injectives

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u} [Category.{v} B] [Abelian B]

/-- A complex is K-injective if and only if every morphism to it from an acyclic complex is zero
in the homotopy category. -/
lemma isKInjectiveHomotopyCategory_iff_isKInjective (I : CochainComplex A ℤ) :
    IsKInjectiveHomotopyCategory I ↔ I.IsKInjective := by
  refine ⟨fun h ↦ ⟨fun {M} f hM ↦ (HomotopyCategory.quotient_map_eq_zero_iff f).1
    (h M hM ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map f))⟩, fun h M hM f ↦ ?_⟩
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map_surjective f
  exact (HomotopyCategory.quotient_map_eq_zero_iff g).2 (h.nonempty_homotopy_zero g hM)

end DCAG.Injectives
