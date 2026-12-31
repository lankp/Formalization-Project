/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalCohomology/DepthVanishing/Supported.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedTriangulated
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import Mathlib.CategoryTheory.Monoidal.Limits.Cokernels
public import Preliminaries.Categories.Subobject.Quotient
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedColimits
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Defs
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Functoriality
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.KInjective.Enlargement
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Preliminaries.MoreOnAlgebra.HomComplex.Basic
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom
public import Preliminaries.MoreOnAlgebra.KFlat.Basic
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.Iso
public import Preliminaries.MoreOnAlgebra.KFlat.LargeUniverse
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Preliminaries.MoreOnAlgebra.LocalCohomology.SectionsWithSupport
public import Preliminaries.MoreOnAlgebra.Matlis

/-!
# Sections with support are linear

Let `A` be a commutative ring and `T` a subset of its spectrum. The functor that sends a module to
its sections with support in `T` is linear.

## Main results

* `DCAG.LocalCohomology.sectionsWithSupportInFunctor_linear`: the statement above.

## References

* [Stacks Project, Tag 0EF4](https://stacks.math.columbia.edu/tag/0EF4)
* [Stacks Project, Tag 0EEZ](https://stacks.math.columbia.edu/tag/0EEZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

universe u v

namespace DCAG.LocalCohomology

variable (A : Type u) [CommRing A]

/-- The functor of sections with support in `T` is linear. -/
instance sectionsWithSupportInFunctor_linear (T : Set (PrimeSpectrum A)) :
    Functor.Linear A (sectionsWithSupportInFunctor.{u, v} A T) where
  map_smul _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subtype.ext rfl)

end DCAG.LocalCohomology
