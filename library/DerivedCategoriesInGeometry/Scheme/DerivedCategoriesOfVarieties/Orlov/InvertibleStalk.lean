/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/Orlov/CoherentAutoequivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.Defs
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Preliminaries.Categories.Abelian.InjectiveResolutionLift
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMap
public import Preliminaries.DerivedCategories.HomotopyLimit
public import Preliminaries.ModulesOnSites.Sheaf.GlobalSectionSmul
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.Coherent
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import SchemeTheory.AlgebraicAndFormalGeometry.DerivedCompletionRinged.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.StalkGenerator
public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic
public import SchemeTheory.PropertiesOfSchemes.Stalk

/-!
# Stalks of invertible modules, and linearity of the inclusion of full subcategories

## Main results

* `AlgebraicGeometry.nontrivial_stalk_of_isInvertible`: the stalks of an invertible module are
  nonzero.
* `CategoryTheory.ObjectProperty.linear_ιOfLE`: the inclusion of a full subcategory into a larger
  one is linear.

## References

* [Stacks Project, Tag 0G27](https://stacks.math.columbia.edu/tag/0G27)
* [Stacks Project, Tag 0FZR](https://stacks.math.columbia.edu/tag/0FZR)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.PerfectComplexes
open DCAG.Perfect.BoundedLocallyFreeComplexes (PerfectDerivedCategory)
open AlgebraicGeometry.SheafOfModules (CoherentModules)
open scoped TensorProduct

universe u

namespace DCAG.AlgebraicGeometry.DerivedVarieties.Orlov

attribute [local instance 100000] HasDerivedCategory.standard

/-! ### Supports of twisted pullbacks -/

section Support

variable {X Y : Scheme.{u}}

/-- An invertible module in the sense of `DCAG.SheafOfModules` is an `IsInvertibleModule`. -/
private theorem isInvertibleModule_of_isInvertible (L : Y.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L) :
    DCAG.Ample.IsInvertibleModule Y L :=
  hL

/-- The stalks of an invertible module are nonzero. -/
theorem nontrivial_stalk_of_isInvertible (L : Y.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L) (y : Y) :
    Nontrivial (TopCat.Presheaf.stalk (C := Ab.{u}) L.presheaf y) := by
  have := isInvertibleModule_of_isInvertible L hL
  obtain ⟨g, -, hg⟩ := AlgebraicGeometry.Scheme.Modules.exists_generator_stalk L y
  exact ⟨⟨g, 0, fun h0 ↦ one_ne_zero (hg 1 (by rwa [one_smul]))⟩⟩

end Support

/-! ### The automorphism and the invertible module -/

/-- The inclusion of a full subcategory into a larger one is linear. -/
instance linear_ιOfLE {R : Type*} [Semiring R] {C : Type*} [Category* C] [Preadditive C]
    [Linear R C] {P P' : ObjectProperty C} (h : P ≤ P') : (ObjectProperty.ιOfLE h).Linear R where
  map_smul _ _ := rfl

end DCAG.AlgebraicGeometry.DerivedVarieties.Orlov
