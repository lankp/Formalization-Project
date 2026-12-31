/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Etale/Facts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Preliminaries.CommutativeAlgebra.Homology.ProjectiveDimension
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Preliminaries.DividedPowerAlgebra.TateResolution.DegreeZero
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedPolynomialMap
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.ScalarRestriction
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.ExistsUnique
public import Preliminaries.ModulesOnSites.Sheaf.KoszulStalk
public import Preliminaries.MoreOnAlgebra.Etale.Height
public import Preliminaries.MoreOnAlgebra.Perfect.Module
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.SingleOfCanonical
public import Preliminaries.SetTheory.Affine
public import Preliminaries.SetTheory.FlatSurjective
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import Preliminaries.SheavesOfModules.Differential
public import Preliminaries.SheavesOfModules.FreeBasis
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.FiniteLimits
public import SchemeTheory.Descent.AffineHomDescentCocycle
public import SchemeTheory.Descent.FpqcAffine
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.LocalOnTarget.Unramified
public import SchemeTheory.Descent.ProperFpqcLocalAtTarget
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.SchemeProperty.Reduced
public import SchemeTheory.Descent.SchemeProperty.ReducedSmoothLocal
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
public import SchemeTheory.Divisors.FibreDictionary
public import SchemeTheory.Divisors.Implications
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.RegularToQuasiRegular
public import SchemeTheory.GroupoidSchemes.Relations.PreRelations
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheaf
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Defs
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.RegularSchemes
public import SchemeTheory.MoreOnMorphisms.Morphisms.PseudoCoherent
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.AffineLocal
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.MorphismsOfSchemes.Etale.FlatUnramified
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.MorphismsOfSchemes.Unramified.FiberCriterion
public import SchemeTheory.PropertiesOfSchemes.Regular
public import SchemeTheory.Schemes.Points.FieldValued
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import SchemeTheory.TopologiesOnSchemes.Fppf.Continuous
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import SchemeTheory.TopologiesOnSchemes.Fppf.Sheafification
public import SchemeTheory.TopologiesOnSchemes.Spaces.Coproduct
public import SchemeTheory.Varieties.Smooth.GeometricallyReducedFibres
import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.EtaleFpqcLocalAtTarget
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace

/-!
# Properties of étale morphisms

## Main results

* `AlgebraicGeometry.isRegular_of_etale`: a scheme that is étale over a regular scheme is regular.

## References

* [Stacks Project, Tag 03PC](https://stacks.math.columbia.edu/tag/03PC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

add_to_stacks 03PC "flat_unramified_finite_presentation"
  AlgebraicGeometry.etale_iff_flat_and_locallyOfFinitePresentation_and_unramified

add_to_stacks 03PC "base_change" AlgebraicGeometry.Etale.etale_isStableUnderBaseChange
add_to_stacks 03PC "composition" AlgebraicGeometry.Etale.etale_comp

add_to_stacks 03PC "reduced" AlgebraicGeometry.isReduced_of_etale

/-- A scheme that is étale over a regular scheme is regular. -/
@[stacks 03PC "regular"]
theorem isRegular_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] (hY : IsRegular Y) :
    IsRegular X :=
  isRegular_of_smooth f inferInstance hY

end AlgebraicGeometry
