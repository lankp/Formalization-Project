/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/SubbundleTopChern/RankOneInputs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.FiniteLocallyFree
public import SchemeTheory.ChowHomologyAndChernClasses.Bivariant.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.GradedAlgebraSheafQuasicoherent
public import SchemeTheory.ConstructionsOfSchemes.Constructions.SymmetricAlgebraAffinePieces
public import Preliminaries.ModulesOnSites.Constructions.DirectSumQuasiCompactSections
public import SchemeTheory.ConstructionsOfSchemes.FPAlgebraSheaf.Locality
public import Preliminaries.CommutativeAlgebra.SymmetricAlgebra.FinitePresentation
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.RankSections
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.AffinePairStructureSheaf
public import SchemeTheory.DeRhamCohomology.DeRham.LineBundle.Laurent
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.PullbackIsos
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeDominating.Basic
public import SchemeTheory.LimitsOfSchemes.ModuleDescent.InvertibleInput
public import Preliminaries.CommutativeAlgebra.Length.RingEquiv
public import SchemeTheory.Varieties.ComponentMultiplicity.Basic
public import SchemeTheory.Divisors.Chow.UniversalPrincipalDivisor.InfinityCartier
public import Mathlib.Data.ENat.BigOperators
public import SchemeTheory.MorphismsOfSchemes.Birational.GenericResidueField
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.IdealSheafStalk
public import Preliminaries.CommutativeAlgebra.Blowup.Affine
public import SchemeTheory.ChowHomologyAndChernClasses.SchemeTheoreticImage
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
public import SchemeTheory.ChowHomologyAndChernClasses.ChernComponentModuleIso
public import SchemeTheory.Divisors.Reflexive.HullExtension
public import SchemeTheory.Divisors.RegularSectionAssociatedPoints
public import Preliminaries.CommutativeAlgebra.UnitsNormalProper.Hartogs
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.ClosedSubscheme
public import Preliminaries.HomologicalAlgebra.Abelian.GrothendieckGroup
public import SchemeTheory.PropertiesOfSchemes.StalkSupport
public import SchemeTheory.Divisors.Meromorphic.DenominatorRule
public import SchemeTheory.Divisors.RegularSectionExistence
public import SchemeTheory.PropertiesOfSchemes.UnitStalk
public import SchemeTheory.PropertiesOfSchemes.TensorStalkGenerators
public import SchemeTheory.SemistableReduction.Curves.Models.SpecialFiberPrincipal
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.Tactic
public import Mathlib.RingTheory.SimpleModule.Rank
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.RingTheory.Flat.Domain
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.Existence
public import Preliminaries.CommutativeAlgebra.HilbertSamuel.Dimension
public import SchemeTheory.Divisors.ReesAlgebra.Proper
public import SchemeTheory.Divisors.Transform.GenericPoints
public import SchemeTheory.Varieties.GeometricFieldChange.QuasiFiniteCodimensionOne
public import Preliminaries.CommutativeAlgebra.InvertibleRankOneModule.Basic
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.AffineSpaceSmooth
public import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.SmoothCurve
public import SchemeTheory.Divisors.CanonicalSectionNonvanishing
public import SchemeTheory.Divisors.RegularSectionIntegral
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecBaseChange.Adjunction
public import Preliminaries.SheavesOfModules.ProjTwistFunctor.TensorExact
public import SchemeTheory.ChowHomologyAndChernClasses.JacobsonDimension
public import SchemeTheory.Divisors.EffectiveCartier.Codimension
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import SchemeTheory.PropertiesOfSchemes.SchemeTypesAndCatenary.Catenary
public import Preliminaries.MoreOnAlgebra.Excellent.Basic
public import SchemeTheory.MorphismsOfSchemes.Support.PullbackSkyscraper
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportPullback.Basic
public import Preliminaries.SheavesOfModules.SymmetricSituation.DegreeOnePiece
public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionFullyFaithful.SectionsComplete
public import SchemeTheory.MorphismsOfSchemes.PartTwo.Basic
public import SchemeTheory.Divisors.DivisorPicardClass
public import Preliminaries.ModulesOnSites.Sheaf.DirectSumSeparated
public import SchemeTheory.AlgebraicAndFormalGeometry.CoherentAdicPro
public import SchemeTheory.Divisors.CartierAffineLocalConverse.Basic
public import SchemeTheory.ConstructionsOfSchemes.SymmetricSituation.DegreeOneGeneration
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpec.FunctorOfPoints
public import Preliminaries.SheavesOnSpaces.Basis.ModuleHomOnBasis
public import SchemeTheory.Descent.TrivialModulePullback
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.UniversalProperty

/-!
# Inputs for the class of a subbundle of corank one

Three facts used to compute the class of a subbundle of corank one in a vector bundle.

* **The dual of an invertible module.** For `ℒ` invertible on a scheme, `ℒ^∨ = SheafHom(ℒ, 𝒪)` is
  invertible and `ℒ^∨ ⊗ ℒ ≅ 𝒪` (Stacks 01CT), so `c₁(ℒ^∨) ∩ α = -(c₁(ℒ) ∩ α)` (Stacks 02SP).
* **The line bundle `𝐕(ℒ)` as a total space.** The total space of the line bundle attached to an
  invertible module is identified with its vector bundle `𝐕(ℒ)`; under this identification the
  module morphism attached to a point is the one of the functor of points of `𝐕(ℒ)`, and the zero
  section of the total space is the zero section of `𝐕(ℒ)`.

## References

* [Stacks Project, Tag 01CT](https://stacks.math.columbia.edu/tag/01CT)
* [Stacks Project, Tag 02SP](https://stacks.math.columbia.edu/tag/02SP)
* [Stacks Project, Tag 0F96](https://stacks.math.columbia.edu/tag/0F96)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Chow

variable {X : Scheme.{u}} (L : X.Modules)
  [hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]

/-- **The dual of an invertible module is invertible** (Stacks 01CT), at the spelling of the dual
as `SheafHom(ℒ, 𝒪_X)` used for vector bundles. -/
@[ega "0 5.4.3" "special case"]
theorem isInvertible_dualSheaf :
    DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      (DCAG.AlgebraicGeometry.ReflexiveModules.dualSheaf L) :=
  have : DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property L := hL
  DCAG.SheafOfModules.Invertible.isInvertible_dualSheaf X.presheaf
    (structureSheafRing X.toRingedSpace).property L

end DCAG.Chow

end
