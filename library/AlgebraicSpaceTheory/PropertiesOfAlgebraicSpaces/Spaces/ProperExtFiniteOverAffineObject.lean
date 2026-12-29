/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProperExtFiniteOverAffineObject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperExtFinite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModelSlices
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModelLinear
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceCokernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceFiniteFamilies
public import Preliminaries.ModulesOnSites.Topologies.CoherentExtensionOnSite
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomRestriction
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomTriangulated
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSheafHomContravariantCommShift
public import Preliminaries.CohomologyOnSites.InternalHom.FromTheStructureSheaf
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomAdditive
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomQuasiIso
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomFiniteFree
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.CohomologyOnSites.Perfect.PerfectnessAlongAnExactFunctor
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import Preliminaries.CohomologyOnSites.InternalHom.HomFromStructureSheafLinear
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomBoundedBelow
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorHomAdjunction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationQcqs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ChartSliceTransport
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedPerfectPseudoCoherentTransport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionCoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionReadingsFunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Basic
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Flat.LimitExactness
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.TensorLimit
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotPow
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Finiteness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartSurjectivityFromCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsKernel
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentChartSectionsFinite
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentNoetherian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerQuasicoherent
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.PowerSeriesSurjection
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Ideal.Maps
public import Preliminaries.CommutativeAlgebra.Noetherian.ArtinRees
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CokernelAffineSurjectivityFromCartesian
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.CoherentCompletionFunctor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.LeftQuasiInverse
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.UnitIdeal
public import Mathlib
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.FormalGlueingCategory.GlueingDatum
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingCategory.Adjunction
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingComplex.Basic
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingComplex.Exact
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingFlatIsomorphism
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Modules
public import Preliminaries.SheavesOnSpaces.Glueing.Sheaf
public import Preliminaries.SheavesOnSpaces.Glueing.MapGluing
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.BaseChange
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.MainTheorem
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotientBijective
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedQuasicoherentSelfChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedModuleEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.Noetherian.CoherentHomology
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.Filtration
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleFiniteType
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.SheafOfDifferentialsSchemeComparison
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChowTwistWitness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import Preliminaries.MoreOnAlgebra.DerivedCategory.PerfectApproximation
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryEquivalence
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import SchemeTheory.MorphismsOfSchemes.IdealSheafRestrict.Basic
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AffineCovering
public import SchemeTheory.CohomologyOfSchemes.Cech.AffineVanishing
public import Preliminaries.CohomologyOfSheaves.CechTotalComplex.AlternatingCechComputesDerivedSections
public import SchemeTheory.ConstructionsOfSchemes.ModuleHomGlue.Pullback
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Twist
public import SchemeTheory.ConstructionsOfSchemes.ProjInclusionTwist.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjMapDomain.EventualBijective
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.CanonicalSymSurjective
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.DegreeOne
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperModuleCohomologyFiniteAffine

/-!
# Finite Ext groups on an algebraic space proper over an affine Noetherian object

Let `S` be a scheme, `V` an object of the big fppf site of `S` whose scheme is affine and locally
Noetherian, and `f : X ⟶ V` a proper morphism of algebraic spaces over `S`.  The ring
`Γ(V, 𝒪_V)` acts on every `𝒪_X`-module through the functions `f^♯ x` it pulls back to `X`
(`AlgebraicGeometry.Space.pullbackToGlobalFunctions`).  This file proves that for this action

* the cohomology `Hⁱ(X, 𝓕)` of a coherent `𝒪_X`-module is a finite `Γ(V, 𝒪_V)`-module
  (Stacks 08AS over the affine object `V` rather than over the base `S = Spec A` of the site);
* for `K ∈ D⁻_Coh(𝒪_X)` and `L ∈ D⁺_Coh(𝒪_X)` the groups `Hom_{D(𝒪_X)}(K, L[n])` are finite
  `Γ(V, 𝒪_V)`-modules (Stacks 0D0T over `V`).

The case `V = Spec A` the base of the site is
`AlgebraicGeometry.Space.moduleFinite_cohomology_of_isProper` and
`AlgebraicGeometry.Space.moduleFinite_hom_shift_of_isProper`; the proofs below are those
proofs, with the action of `A` through the base of the site replaced by an arbitrary ring
homomorphism `ψ : R →+* Γ(X, 𝒪_X)` along which the cohomology of coherent modules is finite.

## References

* [Stacks Project, Tag 08AS](https://stacks.math.columbia.edu/tag/08AS)
* [Stacks Project, Tag 0D0T](https://stacks.math.columbia.edu/tag/0D0T)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite Abelian
open DCAG.Cohomology.SiteModules

universe w u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The functions of an affine object, on its identity chart -/

section Chart

variable (V : BigFppfOver B S hS)

/-- The pullback of functions along a morphism `f : X ⟶ V` to an object of the site, as a ring
homomorphism into the global sections of the structure sheaf of the small étale ringed site
of `X`. -/
abbrev objectRingHom {X : AlgebraicSpaces B S hS}
    (f : X ⟶ (⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩ : AlgebraicSpaces B S hS)) :
    Γ((BigFppfOver.toScheme B S hS).obj V, ⊤) →+* GlobalSectionRing
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) :=
  pullbackToGlobalFunctions B S hS X V f

end Chart

/-! ### Ext out of the structure sheaf, for an arbitrary action -/

section ExtUnit

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian

variable (B S hS) (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)
  {R : Type u} [CommRing R]
  (ψ : R →+* GlobalSectionRing
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X hX).O))

/-- The `𝒪`-modules on the small étale site of an algebraic space, at the universe of the
structure rings, have enough injectives. -/
local instance (priority := 5000) enoughInjectives_modules_extObj :
    EnoughInjectives (Modules.{u, u} B S hS X hX) :=
  enoughInjectives_modules B S hS X hX

end ExtUnit

/-! ### Stacks 0D0T for an arbitrary action -/

section Main

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian

end Main

end AlgebraicGeometry.Space

end
