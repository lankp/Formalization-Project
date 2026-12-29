/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/CompactObjects/CompactGenerationOfAbelianSheaves.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafify
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Localization.Equivalence
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.CategoryTheory.Abelian.Projective.Basic
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.ShrinkYoneda
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Preliminaries.SitesAndSheaves.WeaklyContractible
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.Group
public import Preliminaries.ModulesOnSites.GrothendieckAbelianSmall
public import Preliminaries.ModulesOnSites.Sites.QuasiCompact.ModuleSections
public import Preliminaries.DerivedCategories.CompactObjects.ThickSubcategory
public import Preliminaries.DerivedCategories.CompactObjects.CellStructure
public import Preliminaries.DerivedCategories.CompactObjects.CompactGenerators
public import Preliminaries.MoreOnAlgebra.KFlat.FilteredColimitShifts
public import Preliminaries.MoreOnAlgebra.Perfect.Characterizing
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Compact generation of the derived category of abelian sheaves

The unbounded derived category of abelian sheaves on a site with enough quasi-compact weakly
contractible objects is compactly generated.

Abelian sheaves are the sheaves of modules over the constant sheaf of rings `ℤ`: an additive
map of abelian sheaves is automatically `ℤ`-linear, and an abelian sheaf carries a unique
action of the constant sheaf `ℤ`, which extends along the sheafification of the scalars. So the
forgetful functor from sheaves of modules over that sheaf of rings to abelian sheaves is an
equivalence, it induces an equivalence of derived categories, and compact generation transports
across it.

## Main results

* `DCAG.Cohomology.hasSheafify_ringCat` and
  `DCAG.Cohomology.wEqualsLocallyBijective_ringCat`: sheafification of presheaves of rings in
  a universe containing the site.

## Implementation notes

The rank-one module is `ULift ℤ`, since the sheaf of rings has to take values in the universe
of the module sections. Its action on an abelian group is transported along `ULift.ringEquiv`,
and agrees with the canonical one because scalar multiplication by an integer is iterated
addition.

The transport of compact generation only uses that the functor is an additive equivalence
commuting with the shift, so it is stated for such a functor between additive categories with
a shift rather than for the derived categories themselves.

## References

* [Stacks Project, Tag 0F4Q](https://stacks.math.columbia.edu/tag/0F4Q)
* [Stacks Project, Tag 09SQ](https://stacks.math.columbia.edu/tag/09SQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe z s t u v w

namespace DCAG.Cohomology

attribute [local instance] HasDerivedCategory.standard

/-! ### Transport of compact generation -/

/-- An additive equivalence of abelian categories induces an equivalence of their derived
categories. -/
theorem isEquivalence_mapDerivedCategory
    {A D : Type*} [Category A] [Category D] [Abelian A] [Abelian D]
    [HasDerivedCategory A] [HasDerivedCategory D]
    (F : A ⥤ D) [F.IsEquivalence] [F.Additive] : F.mapDerivedCategory.IsEquivalence := by
  let e := F.asEquivalence
  have _ : e.functor.Additive := ‹F.Additive›
  have _ : e.inverse.Additive := e.toAdjunction.right_adjoint_additive
  let ec := e.mapHomologicalComplex (ComplexShape.up ℤ)
  exact Localization.isEquivalence DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) DerivedCategory.Q
    (HomologicalComplex.quasiIso D (ComplexShape.up ℤ))
    (e.functor.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    e.functor.mapDerivedCategory
    (e.inverse.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    e.inverse.mapDerivedCategory
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ e.inverse.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ec.unitIso.symm _ ≪≫ Functor.leftUnitor _)
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ e.functor.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ec.counitIso _ ≪≫ Functor.leftUnitor _)

end DCAG.Cohomology

end
