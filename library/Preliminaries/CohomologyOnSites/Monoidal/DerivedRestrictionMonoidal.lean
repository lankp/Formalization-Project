/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/DerivedRestrictionMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; one abbreviation
removed; docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExtensionByZeroTensor
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionMonoidalSheafTensor
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.MapDerivedCategoryMonoidal
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs

/-!
# The derived restriction to a localized site is monoidal

Let `(C, O)` be a ringed site and `U` an object of `C`. The restriction of `O`-modules to `C/U` is
exact and monoidal and preserves K-flat complexes. So the functor `D(O) ⟶ D(O_U)` is monoidal for
the derived tensor products.

## Main definitions

* `DCAG.Cohomology.DerivedRestriction.mapDerivedCategoryMonoidal`: the monoidal structure on this
  functor.

## References

* [Stacks Project, Tag 0E8K](https://stacks.math.columbia.edu/tag/0E8K)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open DCAG.DerivedTensor.RingedSite (Modules)
open DCAG.DerivedTensor.ExtensionByZero (restriction)

universe u

namespace DCAG.Cohomology.DerivedRestriction

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat HasDerivedCategory.standard
  SheafOfModules.monoidalCategorySheafTensor SheafOfModules.symmetricCategorySheafTensor
  SheafOfModules.monoidalPreadditiveSheafTensor SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor CochainComplex.symmetricCategory

variable (X : RingedSite.{u, u, u}) (U : X.C)
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (X.J.over U) AddCommGrpCat.{u}]
  [(X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The restriction to `C/U` of a K-flat complex is K-flat (Tag 0E8K). -/
theorem kFlat_restriction (K : CochainComplex (Modules X.O) ℤ)
    (hK : CochainComplex.KFlatBifunctor.KFlat (curriedTensor (Modules X.O)) K) :
    CochainComplex.KFlatBifunctor.KFlat (curriedTensor (Modules (X.O.over U)))
      (((restriction X U).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  DCAG.DerivedTensor.ExtensionByZero.kFlat_restrictionComplex X U K hK

/-- The restriction of `O`-modules to `C/U` preserves small colimits. -/
instance preservesColimitsOfSize_restriction :
    PreservesColimitsOfSize.{0, 0} (restriction X U) :=
  have _h : PreservesColimitsOfSize.{u, u} (restriction X U) :=
    DCAG.SheafOfModules.pushforward_preservesColimits (J := X.J.over U) (K := X.J)
      (Over.forget U) (𝟙 ((DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O).over U))
  preservesColimitsOfSize_shrink _

/-- The restriction of `O`-modules to `C/U` is monoidal. -/
@[instance_reducible]
def sheafRestrictionMonoidal : (restriction X U).Monoidal :=
  DCAG.SheafOfModules.SliceRestriction.overFunctorMonoidalSheafTensor X.O U

/-- The derived restriction `D(O) ⟶ D(O_U)` to `C/U` is monoidal for the derived tensor products. -/
@[instance_reducible]
def mapDerivedCategoryMonoidal :
    letI := DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal X.O
    letI := DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal (X.O.over U)
    (restriction X U).mapDerivedCategory.Monoidal :=
  letI := sheafRestrictionMonoidal X U
  Functor.mapDerivedCategoryMonoidal (restriction X U) (kFlat_restriction X U)
    (DCAG.SheafOfModules.DerivedMonoidal.exists_kFlat_resolution X.O)
    (DCAG.SheafOfModules.DerivedMonoidal.exists_kFlat_resolution (X.O.over U))

end DCAG.Cohomology.DerivedRestriction

end
