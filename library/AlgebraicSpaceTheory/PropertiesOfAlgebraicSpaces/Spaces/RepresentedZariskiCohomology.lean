/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedZariskiCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartCohomologyVanishing
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineSpaceModuleCohomologyVanishing
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Divisors.MorphismWeaklyAssociated.SpaceEtalePullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IsoInvariance
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartZariskiStalkOrdinary
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionCoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartStalkTensorIsomorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesGlobalSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportChartZariski
public import Preliminaries.CohomologyOnSites.Acyclicity.TotallyAcyclicSheaves
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatFibre
public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ComplexRank
public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ExteriorRank
public import Preliminaries.CommutativeAlgebra.MittagLeffler.Projective
public import Preliminaries.DerivedCategories.AffineMorphismCohomology.AcyclicQuasiIso
public import Preliminaries.DerivedCategories.DerivedFunctorOfAnAcyclicComplex
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.DerivedCategories.StrictlyPerfectRestrictionOfLE
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkFinitePresentation
public import Preliminaries.Topology.Dimension.NowhereDense
public import SchemeTheory.CohomologyOfSchemes.HigherRank.Basic
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.ConstructionsOfSchemes.ProjAmple.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Descent.FlatBaseChange.Descent
public import SchemeTheory.Descent.ModuleFiniteness.FiniteType
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
public import SchemeTheory.Divisors.IdealTimesModule
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.TorsionQuasicoherent.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.EtaleCohomology.StalkEquivalence.FieldFiber
public import SchemeTheory.MoreOnFlatness.EssentialFinitePresentation
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.EtalePullback
public import SchemeTheory.MoreOnFlatness.WeaklyAssociatedTensorPullback
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedBaseChange
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.PropertiesOfSchemes.Divisors.SupportedSections.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteTypePullbackScheme
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian
public import SchemeTheory.Varieties.CurveTensorEulerUnit.Symmetry
public import SchemeTheory.Varieties.FreeStalkBasis.BiprodPowStalk
public import SchemeTheory.Varieties.TwistedSheaf.ZeroDimensionalTensor

/-!
# The direct image from the small étale to the Zariski site is left exact

Let `U` be an object of the big fppf site over a scheme `S`, with underlying scheme `T`, and let
`h_U = yoneda.obj U` be the algebraic space it represents. The direct image `ε_*` of
`𝒪_{h_U}`-modules to the Zariski opens of `T` is additive and left exact, and the category of
`𝒪_{h_U}`-modules has enough injectives.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.SheafOfModules.Tensor (ringSheaf)

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)

/-- `ε_*` is additive: on underlying presheaves it is restriction along the inclusion of the Zariski
opens. -/
instance additive_representedZariskiDirectImage :
    (SheafOfModules.pushforward.{u} (selfOpensStructureMap B S hS U)).Additive where
  map_add := rfl

/-- `ε_*` is left exact: limits of sheaves of modules are computed on underlying presheaves, where
`ε_*` is restriction along the inclusion of the Zariski opens. -/
instance preservesFiniteLimits_representedZariskiDirectImage :
    PreservesFiniteLimits (SheafOfModules.pushforward.{u} (selfOpensStructureMap B S hS U)) :=
  DCAG.SheafOfModules.preservesFiniteLimits_pushforward _

/-- The category of `𝒪_{h_U}`-modules has enough injectives. -/
theorem enoughInjectives_representedModules :
    EnoughInjectives (SheafOfModules.{u} (representedStructureRingSheaf B S hS U)) :=
  enoughInjectives_modules B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)

end AlgebraicGeometry.Space
