/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/
CartesianObjectsTriangulatedSubcategory.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.DerivedCategory.Existence
public import Preliminaries.Injectives.KInjective.Enlargement

/-!
# The derived category of a Grothendieck abelian category is locally small

## Main results

* `DerivedCategory.locallySmall_of_isGrothendieckAbelian`: every model of the derived category of a
  Grothendieck abelian category is locally small in the universe of the category.

## References

* [Stacks Project, Tag 079Q](https://stacks.math.columbia.edu/tag/079Q)
-/

public section

open CategoryTheory

universe w d v u

/-- Every model of the derived category of a Grothendieck abelian category is locally small in the
universe in which the category is. -/
instance DerivedCategory.locallySmall_of_isGrothendieckAbelian (A : Type u) [Category.{v} A]
    [Abelian A] [h : HasDerivedCategory.{d} A] [IsGrothendieckAbelian.{w} A] :
    LocallySmall.{w} (DerivedCategory A) :=
  let := DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{w} A
  MorphismProperty.locallySmall_of_hasLocalization
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) (@DerivedCategory.Q A _ _ h)

end
