/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineFlatChartDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenImmersionSurjectiveOnPointsIso
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeSpaceMapComp
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidInSpaces.PointwiseBaseChange
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Gorenstein.EtaleCharts
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SpectrumOfCountableRing
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IsoInvariance
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SectionOpenImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.SmoothMonomorphismOpenImmersion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.IndQuasiAffineFpqcSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.LocalProperties.EtaleLocalList
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismToAffineScheme
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenImmersionCoverRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceDeterminedByPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureMorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import Preliminaries.Categories.Monoidal.ActionGroupoid
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CommutativeAlgebra.CountableRing
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibre
public import SchemeTheory.Descent.AffineFlatChartCandidate
public import SchemeTheory.EtaleCohomology.PullbackStalk.SitePoint
public import SchemeTheory.EtaleCohomology.StalkEquivalence.FieldFiber
public import SchemeTheory.MoreOnMorphisms.Fibres
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Subcanonical
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.FibreScheme
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Notions
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.Examples.ArithmeticConic.Conic

/-!
# The conic `xy = 25z²` over `ℤ[√-3]` as a family of algebraic spaces

Let `R = ℤ[√-3]`, let `B` be a big fppf site that contains `Spec R`, and let `f : Y ⟶ Spec R` be the
conic `xy = 25z²`.  It is of finite type, so `Y` is in the site.  As a morphism
of algebraic spaces over `Spec R`, `f` is proper, flat and Gorenstein.

## Main results

* `DCAG.Examples.ArithmeticConic.isProperHom_conic`, `…isFlatHom_conic`,
  `…isGorensteinHom_conic`: the conic is proper, flat and Gorenstein.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Example 8.5.
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Space CategoryTheory DCAG.AlgebraicSpace

universe u

namespace DCAG.Examples.ArithmeticConic

variable (B : BigFppfSite.{u})

/-- `Spec ℤ[√-3]` lies in every big fppf site. -/
local notation "hR" => Space.contains_spec_of_countable B BaseRing

/-- The morphism of schemes underlying `conicSiteHom` is the structure morphism of the conic. -/
theorem toScheme_map_conicSiteHom :
    (BigFppfOver.toScheme B _ hR).map (conicSiteHom hR) = conicMap := rfl

/-- **Example 8.5** (`ex:arithmetic_conic_bundle`), properness. The conic bundle is proper.

Source statement: "Since $Y$ is closed in $\mathbf{P}^2_S$, $f$ is proper." -/
@[paper Lan26g "ex:arithmetic_conic_bundle" "(proper)"]
theorem isProperHom_conic : IsProperHom (conic hR) :=
  (DCAG.Examples.Elliptic.isProper_yoneda_map_iff (conicSiteHom hR)).2 isProper_conicMap

/-- **Example 8.5** (`ex:arithmetic_conic_bundle`), flatness. The conic bundle is flat.

Source statement: "We check that $f$ is flat." -/
@[paper Lan26g "ex:arithmetic_conic_bundle" "(flat)"]
theorem isFlatHom_conic : IsFlatHom (conic hR) :=
  holdsOnEveryEtaleChart_yoneda_map B _ hR AlgebraicGeometry.Flat.isEtaleLocalOnSourceAndTarget
    (conicSiteHom hR) flat_conicMap

/-- **Example 8.5** (`ex:arithmetic_conic_bundle`), the Gorenstein property. The conic bundle is
Gorenstein.

Source statement: "As $f$ is also flat, it is Gorenstein." -/
@[paper Lan26g "ex:arithmetic_conic_bundle" "(Gorenstein)"]
theorem isGorensteinHom_conic : DCAG.AlgebraicSpace.Elliptic.IsGorensteinHom (conic hR) :=
  (isGorenstein_yoneda_map_iff B _ hR _ _ (conicSiteHom hR)
    fun y ↦ (DCAG.Models.GenusZero.isGorenstein_fiber_conicToSpec _ y).toIsLocallyNoetherian).2
      ⟨flat_conicMap, DCAG.Models.GenusZero.isGorenstein_fiber_conicToSpec _⟩

end DCAG.Examples.ArithmeticConic
