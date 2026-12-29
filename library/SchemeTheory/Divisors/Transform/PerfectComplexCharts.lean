/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/Transform/PerfectComplexCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexCoverCriterion
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import SchemeTheory.Divisors.EffectiveCartier
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.BasicProperties
public import Preliminaries.Tags.StacksAttribute
public import Mathlib
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.RingTheory.Extension.Presentation.Submersive
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Preliminaries.CommutativeAlgebra.Matrix.CommSemiring
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.BoundedFreeComplex
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.TrivialIsoOfExact
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.ReductionModNonzerodivisor
public import Preliminaries.MoreOnAlgebra.Projective.Nakayama
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.ElementarySplitting
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.TrivialSummands
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.LocalRing
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.HomEquations
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.PrincipalNeighbourhood
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Preliminaries.MoreOnAlgebra.Matrix.MinorIdeal
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Ideal
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.PropertiesOfSchemes.Stalk
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import SchemeTheory.Schemes.Modules.TildeExactness
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.RingTheory.LocalRing.Module
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.DerivedCategories.StrictlyPerfectRestrictionOfLE
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.FiniteFreeRepresentation
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.OpcyclesFinitePresentation
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Retract
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Topology.Sheaves.Module
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Flat.TorsionFree
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeOpenImmersion
public import SchemeTheory.Divisors.EffectiveCartier.Intersection
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import SchemeTheory.Divisors.EffectiveCartier.StalkwiseRegular
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import SchemeTheory.MorphismsOfSchemes.Closure.ImageQuasicoherent
public import SchemeTheory.MorphismsOfSchemes.Flat.SchemeTheoreticImage
public import Preliminaries.SheavesOnSpaces.OneDimensionalLocal.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePullbackComparison
public import Preliminaries.CohomologyOfSheaves.Perfect.DerivedStalk.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.RelativeTorIndependentBaseChange
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.CohomologyOfSheaves.KFlat.TildeStalkKFlat
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTildePerfect
public import SchemeTheory.Divisors.Norm.NonvanishingLocus
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Affine
public import SchemeTheory.Schemes.ModuleGlobalSections
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.SetTheory.Cardinal.NatCard
public import Preliminaries.CommutativeAlgebra.FiniteLocallyFree.Module
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Pullback
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import SchemeTheory.LimitsOfSchemes.IndexHomUniverse
public import SchemeTheory.LimitsOfSchemes.AffineTilde
public import Preliminaries.CommutativeAlgebra.ModuleLimits.MapDescent
public import Preliminaries.CommutativeAlgebra.Module.DirectLimit.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.FiniteProjective
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.SheafBridge
public import SchemeTheory.MoreOnFlatness.PseudoCoherent.FittingIdeal
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Affine charts of a perfect complex

A perfect object `E` of `D(𝒪_X)` on a scheme `X` is, near every point, represented on an affine
open `U` by a bounded complex of finite free `Γ(X, U)`-modules. This file records that in the
vocabulary of `AlgebraicGeometry.ComplexAndDivisorSituation.AffineChart`, for the situation
`(X, ∅, E)` with the empty divisor, and proves that the ideals of minors `Fit_{i,k}` of the chart
complexes are compatible on overlaps.

## Implementation notes

A perfect complex over a ring is a bounded complex of finite projective modules, which becomes
free only locally: `AlgebraicGeometry.IsAffineOpen.exists_basicOpen_free_baseChange` makes the
finitely many nonzero terms free on a basic open neighbourhood of the point, and the base change
to that basic open is the chart complex. The divisor of the situation plays no role; it is the
unit ideal, with equation `1`.

## References

* [Stacks Project, Tag 0ESP](https://stacks.math.columbia.edu/tag/0ESP)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks Project, Tag 08EB](https://stacks.math.columbia.edu/tag/08EB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits StrictlyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.ComplexAndDivisorSituation

variable {X : Scheme.{u}} {E : DerivedCategory (OXMod.{u, u} X.toRingedSpace)}

/-- Restriction along an open immersion carries perfect objects to perfect objects. -/
theorem isPerfect_restrictFunctor_mapDerivedCategory {Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1} E) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1} (X := Y.toRingedSpace)
      ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E) :=
  DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso (X := Y.toRingedSpace)
    ((Scheme.Modules.derivedRestrictIsoDerivedPullback j).app E).symm
    (RingedSpace.KFlatDerivedPullback.isPerfect_derivedPullback j.toLRSHom.toShHom E hE)

end AlgebraicGeometry.ComplexAndDivisorSituation
