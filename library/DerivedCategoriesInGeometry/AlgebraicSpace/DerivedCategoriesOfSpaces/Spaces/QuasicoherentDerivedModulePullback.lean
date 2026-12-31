/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentDerivedModulePullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SmallEtaleCoveringSieves
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionChartBaseChangeDense
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerre
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSchemeSiteLimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackBounded
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackEtale
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureMorphism
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedDirectSums
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedPullback
public import Preliminaries.CohomologyOnSites.Cech.ComplexOverTheTerminalSlice
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedSerreInducedTStructure
public import Preliminaries.ModulesOnSites.LocallyBijective

/-!
# The derived pullback functor on `D_QCoh` of algebraic spaces

A morphism `f : Y ⟶ X` of algebraic spaces over a scheme `S` has a derived pullback
`Lf^* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`.

## Main definitions

* `AlgebraicGeometry.Space.quasicoherentDerivedModulePullback`
* `AlgebraicGeometry.Space.quasicoherentDerivedModulePullbackCompιIso`

## References

* [Stacks Project, Tag 08F4](https://stacks.math.columbia.edu/tag/08F4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

section General

open DCAG.Cohomology.DerivedPullbackOfToposHom

attribute [local instance 10000] HasDerivedCategory.standard

variable {B S hS}

/-- The functor `Lf^* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` of a morphism `f : Y ⟶ X` of algebraic spaces. -/
noncomputable def quasicoherentDerivedModulePullback (f : Y ⟶ X) :
    QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 ⥤
      QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2 :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ smallEtaleDerivedModulePullback B S hS f)
    fun K ↦ derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _ f K.obj K.property

/-- The functor `Lf^*` on `D_QCoh` is the restriction of `Lf^* : D(𝒪_X) ⥤ D(𝒪_Y)`. -/
noncomputable def quasicoherentDerivedModulePullbackCompιIso (f : Y ⟶ X) :
    quasicoherentDerivedModulePullback f ⋙ ObjectProperty.ι _ ≅
      ObjectProperty.ι _ ⋙ smallEtaleDerivedModulePullback B S hS f :=
  ObjectProperty.liftCompιIso _ _ _

end General

end AlgebraicGeometry.Space
