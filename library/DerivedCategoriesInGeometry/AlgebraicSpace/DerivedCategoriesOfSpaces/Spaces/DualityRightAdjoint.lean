/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DualityRightAdjoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisTag
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SmallEtaleCoveringSieves
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionChartBaseChangeDense
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerreUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSchemeSiteLimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureMorphism
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedDirectSums
public import Preliminaries.CohomologyOnSites.Cech.ComplexOverTheTerminalSlice
public import Preliminaries.Injectives.DerivedCategory.LocallySmall
public import Preliminaries.DerivedCategories.BrownRepresentabilityShrinkHoms
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral

/-!
# The category `D_QCoh` in any model of the derived category

## Main definitions

* `AlgebraicGeometry.Space.QuasicoherentDerivedCategoryOfModel`: the complexes with quasi-coherent
  cohomology, in any model of the derived category of modules.
* `AlgebraicGeometry.Space.PreservesQuasicoherentDerived`: the condition on a functor of derived
  categories that it maps `D_QCoh(𝒪_X)` to `D_QCoh(𝒪_Y)`.

## Main results

* `AlgebraicGeometry.Space.quasicoherentDerivedProperty_isTriangulated`,
  `AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategoryOfModel`,
  `AlgebraicGeometry.Space.locallySmall_quasicoherentDerivedCategoryOfModel`: `D_QCoh(𝒪_Z)` is a
  triangulated subcategory with direct sums and small sets of morphisms.

## References

* [Stacks Project, Tag 0E55](https://stacks.math.columbia.edu/tag/0E55)
* [Stacks Project, Tag 071X](https://stacks.math.columbia.edu/tag/071X)
* [Stacks Project, Tag 08F3](https://stacks.math.columbia.edu/tag/08F3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w w' u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance] isGrothendieckAbelian_modules

attribute [local instance] smallEtaleRingedSite_hasSheafify_addCommGrpCat
  smallEtaleRingedSite_wEqualsLocallyBijective_addCommGrpCat

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The complexes on an algebraic space `Z` with quasi-coherent cohomology, in any model of
`D(𝒪_Z)`. -/
abbrev quasicoherentDerivedProperty (Z : AlgebraicSpaces B S hS)
    [HasDerivedCategory.{w} (Modules.{u, u} B S hS Z.1 Z.2)] :
    ObjectProperty (DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2)) :=
  DerivedCategoryB.derivedCategoryB
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O)))

/-- The category `D_QCoh(𝒪_Z)` in any model of `D(𝒪_Z)`: the full subcategory of the complexes with
quasi-coherent cohomology. -/
abbrev QuasicoherentDerivedCategoryOfModel (Z : AlgebraicSpaces B S hS)
    [HasDerivedCategory.{w} (Modules.{u, u} B S hS Z.1 Z.2)] :=
  (quasicoherentDerivedProperty Z).FullSubcategory

/-! ### The triangulated structure on `D_QCoh` -/

section Triangulated

variable (Z : AlgebraicSpaces B S hS) [HasDerivedCategory.{w} (Modules.{u, u} B S hS Z.1 Z.2)]

omit [HasDerivedCategory.{w} (Modules.{u, u} B S hS Z.1 Z.2)] in
/-- The quasi-coherent modules are a weak Serre subcategory of the modules on `Z`. -/
theorem isWeakSerre_isQuasicoherentOnSite :
    WeakSerre.IsWeakSerre (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O))) :=
  have := quasicoherentSheaves_isWeakSerreClass_schemeUniverse B S hS Z.1 Z.2
  WeakSerre.isWeakSerre_of_isWeakSerreClass _

/-- The category `D_QCoh(𝒪_Z)` is a triangulated subcategory of `D(𝒪_Z)`. -/
instance quasicoherentDerivedProperty_isTriangulated :
    (quasicoherentDerivedProperty Z).IsTriangulated :=
  DerivedCategoryB.derivedCategoryB_isTriangulated _ (isWeakSerre_isQuasicoherentOnSite Z)

/-- The subcategory `D_QCoh(𝒪_Z)` of `D(𝒪_Z)` is closed under isomorphisms. -/
instance quasicoherentDerivedProperty_isClosedUnderIsomorphisms :
    (quasicoherentDerivedProperty Z).IsClosedUnderIsomorphisms :=
  DerivedCategoryB.derivedCategoryB_isClosedUnderIsomorphisms _
    (isWeakSerre_isQuasicoherentOnSite Z)

/-- The subcategory `D_QCoh(𝒪_Z)` of `D(𝒪_Z)` is closed under direct sums. -/
instance quasicoherentDerivedProperty_isClosedUnderCoproducts (I : Type u) :
    (quasicoherentDerivedProperty Z).IsClosedUnderColimitsOfShape (Discrete I) :=
  DCAG.Duality.derivedCategoryB_isClosedUnderCoproducts _ _
    (isWeakSerre_isQuasicoherentOnSite Z)
    (fun M hM => isQuasicoherentOnSite_sigmaObj B S hS Z.1 Z.2 M hM)

/-- The category `D_QCoh(𝒪_Z)` has direct sums. -/
instance hasCoproducts_quasicoherentDerivedCategoryOfModel :
    HasCoproducts.{u} (QuasicoherentDerivedCategoryOfModel Z) := fun I =>
  haveI : HasCoproducts.{u} (DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2)) :=
    DCAG.SmallDerivedCategory.hasCoproducts_derivedCategory _
  inferInstanceAs (HasColimitsOfShape (Discrete I) (quasicoherentDerivedProperty Z).FullSubcategory)

/-- The sets of morphisms of `D_QCoh(𝒪_Z)` are small. -/
instance locallySmall_quasicoherentDerivedCategoryOfModel :
    LocallySmall.{u} (QuasicoherentDerivedCategoryOfModel Z) :=
  haveI : LocallySmall.{u} (DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2)) :=
    DerivedCategory.locallySmall_of_isGrothendieckAbelian _
  inferInstanceAs (LocallySmall.{u} (quasicoherentDerivedProperty Z).FullSubcategory)

end Triangulated

variable {X Y : AlgebraicSpaces B S hS}
  [HasDerivedCategory.{w} (Modules.{u, u} B S hS X.1 X.2)]
  [HasDerivedCategory.{w'} (Modules.{u, u} B S hS Y.1 Y.2)]
  (R : DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
    DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))

/-- The functor `R : D(𝒪_X) ⥤ D(𝒪_Y)` maps `D_QCoh(𝒪_X)` to `D_QCoh(𝒪_Y)`. -/
abbrev PreservesQuasicoherentDerived : Prop :=
  ∀ K : QuasicoherentDerivedCategoryOfModel X,
    quasicoherentDerivedProperty Y (R.obj K.obj)

end AlgebraicGeometry.Space

end
