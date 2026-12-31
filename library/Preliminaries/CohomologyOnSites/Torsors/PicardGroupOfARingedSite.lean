/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Torsors/PicardGroupOfARingedSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules and docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.ModulesOnSites.InvertibleRankOne
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Defs
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Sheaf.Picard
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible

/-!
# The Picard group of a ringed site

## Main definitions

* `DCAG.Cohomology.Torsors.Generators.picardGroupAddCommGroup`: the abelian group structure on the
  Picard group of a ringed site.

## References

* [Stacks Project, Tag 040C](https://stacks.math.columbia.edu/tag/040C)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u v w

namespace DCAG.Cohomology.Torsors.Generators

/-- The abelian group structure on the Picard group of a ringed site. Instance search does not find
`DCAG.SheafOfModules.Picard.instAddCommGroupPicardGroup` for a ringed site. -/
instance picardGroupAddCommGroup (X : RingedSite.{u, v, w})
    [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify X.J AddCommGrpCat.{w}] :
    AddCommGroup (DCAG.SheafOfModules.Picard.PicardGroup X.O.obj
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O).2) :=
  DCAG.SheafOfModules.Picard.instAddCommGroupPicardGroup X.O.obj
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O).2

end DCAG.Cohomology.Torsors.Generators

end
