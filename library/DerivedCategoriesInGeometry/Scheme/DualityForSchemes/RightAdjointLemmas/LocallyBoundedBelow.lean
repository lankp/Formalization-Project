/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/ExactSupportFlatBaseChangeIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectBoundedBelow
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory

/-!
# Bounded below objects are locally bounded below

## Main results

* `AlgebraicGeometry.RingedSpace.isLocallyBoundedBelow_of_isBoundedBelow`: a bounded below object of
  `D(𝒪_X)` is locally bounded below.
-/

public section

open CategoryTheory

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.RingedSpace

/-- A bounded below object of `D(𝒪_X)` is locally bounded below. -/
theorem isLocallyBoundedBelow_of_isBoundedBelow {X : RingedSpace.{u, u}}
    (E : DerivedCategory (StrictlyPerfect.OXMod.{u, u, u} X))
    (hE : DerivedCategoryB.IsBoundedBelow E) : IsLocallyBoundedBelow X E := by
  obtain ⟨n₀, hn₀⟩ := hE
  exact fun _ ↦ ⟨⊤, trivial, n₀, fun i hi ↦ (restrictModules X ⊤).map_isZero (hn₀ i hi)⟩

end AlgebraicGeometry.RingedSpace

end
