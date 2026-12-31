/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DerivedDuality/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Sites.GlobalSections.ModuleCohomologyFilteredColimits
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomologyFilteredColimits
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModelCohomologyFilteredColimits
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModuleCohomologyFilteredColimits
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleEquiUniverseModel
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleModelDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedTensor
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.KFlat.StalkDerivedTensorTransport
public import Preliminaries.CohomologyOnSites.Cech.DegreeZeroAndSheafCondition
public import Preliminaries.CohomologyOnSites.Cech.FirstVanishingAndSections
public import Preliminaries.CohomologyOnSites.Cech.IntegralComplexIsAResolution
public import Preliminaries.CohomologyOnSites.DerivedTensor.BraidingNatIso
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExtensionByZeroDerivedAdjunction
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.FilteredColimits.CohomologyOverAnObject
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorMonoidalClosed
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomLocalization
public import Preliminaries.CohomologyOnSites.InternalHom.InvertibleDerivedSheafHomCounitOnASite
public import Preliminaries.CohomologyOnSites.InternalHom.SliceDerivedBiduality
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.DerivedCategories.DerivedQCoh.DerivedEquivalence
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TensorComplex.BifunctorSingleRightComplex
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorComparisonLeft

/-!
# The derived category of an algebraic space on a small model of its étale site

The derived internal Hom is constructed for ringed sites whose objects, morphisms and sections lie
in one universe. The small étale site of an algebraic space is equivalent to such a site, its model.

## Main definitions

* `AlgebraicGeometry.Space.DerivedModules`: `D(𝒪_X)`.
* `AlgebraicGeometry.Space.modelDerivedEquivalence`: `D(𝒪_X)` is equivalent to the derived category
  of the model.

## Implementation notes

The derived categories are those of `CategoryTheory.HasDerivedCategory.standard`, named explicitly,
since dualizing complexes and the derived biduality morphism are stated there.

## References

* [Stacks Project, Tag 0E4Z](https://stacks.math.columbia.edu/tag/0E4Z)
* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
* [Stacks Project, Tag 07UA](https://stacks.math.columbia.edu/tag/07UA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The model of the small étale site of `F` has binary products. -/
instance smallEtaleModelRingedSite_hasBinaryProducts :
    HasBinaryProducts (smallEtaleModelRingedSite B S hS F hF).C := by
  change HasBinaryProducts (SmallEtaleModel B S hS F)
  have := (smallEtaleModelEquivalence B S hS F).isEquivalence_functor
  exact Adjunction.hasLimitsOfShape_of_equivalence (smallEtaleModelEquivalence B S hS F).functor

/-- The sheaves of modules on the model of the small étale ringed site of `F`. -/
abbrev ModelModules :=
  SheafOfModules.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleModelRingedSite B S hS F hF).O)

/-- The derived category `D(𝒪_X)` of the modules on the algebraic space `F`. -/
abbrev DerivedModules :=
  @DerivedCategory (Modules.{u, u} B S hS F hF) _ _ (HasDerivedCategory.standard _)

/-- The derived category of the sheaves of modules on the model. -/
abbrev ModelDerivedModules :=
  @DerivedCategory (ModelModules B S hS F hF) _ _ (HasDerivedCategory.standard _)

/-- The equivalence of derived categories induced by the equivalence of the modules on `F` with
those on the model. -/
def modelDerivedEquivalence : DerivedModules B S hS F hF ≌ ModelDerivedModules B S hS F hF :=
  smallEtaleModelDerivedEquivalence B S hS ⟨F, hF⟩

end AlgebraicGeometry.Space

end
