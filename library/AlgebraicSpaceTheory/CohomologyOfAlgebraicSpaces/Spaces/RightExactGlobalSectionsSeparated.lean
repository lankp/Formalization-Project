/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RightExactGlobalSectionsSeparated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import SchemeTheory.CohomologyOfSchemes.AmpleH1Vanishing.SectionsEpi
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.EffectiveEtaleDescent
public import SchemeTheory.EtaleMorphismsOfSchemes.NeighborhoodStalkFiber
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionStructureSheafCoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyDegreeZero
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismToAffineScheme
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.WeaklyAssociatedPushforward
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.ConormalAlgebraDegreeZero
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsAlgebra
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealBijection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import SchemeTheory.TopologiesOnSchemes.CartesianOfGlobalPresentation
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCokernels
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.RingHom.Flat
public import Preliminaries.SetTheory.Monomorphism
public import Preliminaries.SetTheory.Pullback
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import SchemeTheory.GroupoidSchemes.Spaces.EquivalenceRelations
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheaf
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SiteLocalSurjectivity
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiCoveringPoints
public import SchemeTheory.TopologiesOnSchemes.Fppf.Continuous
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import SchemeTheory.CohomologyOfSchemes.SerreAffinenessCriterion.VanishingCriterion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyClosed
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.AlgebraicGeometry.Spaces.Decent.ClosedPoints
import all AlgebraicSpaceTheory.DecentAlgebraicSpaces.AlgebraicGeometry.Spaces.Decent.ClosedPoints
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Specializations
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DiagonalProper
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisorSumEffective
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartFinitePoints
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.GlobalSectionsRightExact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralUniversallyClosed
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ImageSystemProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SeparationAxioms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ValuativeCriteria
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenImmersionSurjectiveOnPointsIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsPullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactEtaleLocalTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedGlobalFunctions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SeparatedAffineBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SpecGlobalFunctions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpectralPoints
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.GlobalFunctionsAtlas
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Unramified
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ZariskiMainTheoremGeneral


/-!
# Right exact global sections make an algebraic space separated over `Spec Γ(X, 𝒪_X)`

Let `X` be a quasi-compact, quasi-separated algebraic space over `S` whose global sections are
right exact on quasi-coherent modules, and let `q : X ⟶ Spec A` be a morphism to an affine scheme
inducing a surjection `A ⟶ Γ(X, 𝒪_X)`. Then `q` is universally injective (Stacks 07V4) and
separated (Stacks 07V5).

## References

* [Stacks Project, Tag 07V6](https://stacks.math.columbia.edu/tag/07V6)
* [Stacks Project, Tag 07V4](https://stacks.math.columbia.edu/tag/07V4)
* [Stacks Project, Tag 07V5](https://stacks.math.columbia.edu/tag/07V5)
* [Stacks Project, Tag 07V1](https://stacks.math.columbia.edu/tag/07V1)
* [Stacks Project, Tag 07U5](https://stacks.math.columbia.edu/tag/07U5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

end

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology.SiteModules

attribute [local instance] HasDerivedCategory.standard

universe u

end

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) (T : BigFppfOver B S hS)
    (f : X ⟶ _root_.AlgebraicGeometry.schemeSpace T)
    (s : Γ((BigFppfOver.toScheme B S hS).obj T, ⊤))

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for pullbacks in the presheaf category of the big fppf site is heavy
/-- Pullbacks of presheaves on the big fppf site (instance search times out without this
shortcut). -/
instance hasPullbacks_presheaf_rightExactGlobalSectionsSeparated :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := inferInstance

instance (priority := high) hasPullback_presheaf_rightExactGlobalSectionsSeparated
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

end Space

end AlgebraicGeometry

end

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

end
