/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AdmissibleBlowupExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcOpenSubspaceDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupFlatBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Groupoids.More.FinitePart.Smallness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceDeterminedByPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.EtaleUniversallyBounded
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.PreimagePointSet
import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.ReducedClosedSubspace
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedReduced
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleLocalRingMap
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothLocalAtSource
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RelativeDimension
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DiagonalProperTFAE
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleGeometricPointCriterion
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.RelativeDiagonalMonomorphism
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Chow.IntegralClosedSubspaceMaps
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkBaseChange
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianPoints
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleLocallyRinged
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StalkIndependenceOfGeometricPoint
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
import Preliminaries.Categories.FiberedCategory.CategoryOfElements
import Preliminaries.Categories.FiberedCategory.IdentityFunctor
import Preliminaries.Categories.FiberedInGroupoids.Split
import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociatedFieldExtension
import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Functoriality
import Preliminaries.CommutativeAlgebra.TensorProduct.LocalAlgebra
import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
import Preliminaries.ModulesOnSites.Sheaf.FinitePresentationSections
import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.LocalGeneration
import Preliminaries.MoreOnAlgebra.BaseChange
import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall
import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibre
import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk
import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
import SchemeTheory.Divisors.IdealSheafSections
import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# The restriction of a blowup to an open subspace

The blowup of an algebraic space `X` in a closed subspace `Z` restricts over an open subspace `V` to
the blowup of `V` in `Z ∩ V`.  This is a step of the extension of admissible blowups (Stacks 086D).

## Main definitions

* `AlgebraicGeometry.Space.openSubspace`: an open subspace as an algebraic space.
* `AlgebraicGeometry.Space.openSubspaceRestrict`, `AlgebraicGeometry.Space.closedSubspaceRestrict`:
  the intersection of a subspace with an open subspace `V`, as a subspace of `V`.

## Main results

* `AlgebraicGeometry.Space.IsBlowupAlong.exists_restrictionToOpen`: the restriction of a blowup to
  an open subspace is a blowup.

## References

* [Stacks Project, Tag 086D](https://stacks.math.columbia.edu/tag/086D)
* [Stacks Project, Tag 085S](https://stacks.math.columbia.edu/tag/085S)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Restriction

variable (X : AlgebraicSpaces B S hS)

/-- An open subspace of an algebraic space, as an algebraic space. -/
abbrev openSubspace (V : OpenSubspaces B S hS X.1) : AlgebraicSpaces B S hS :=
  ⟨V.1.toFunctor, V.2.1⟩

/-- The inclusion of an open subspace. -/
abbrev openSubspaceι (V : OpenSubspaces B S hS X.1) : openSubspace B S hS X V ⟶ X :=
  ObjectProperty.homMk V.1.ι

/-- The intersection `U ∩ V` of two open subspaces of `X`, as an open subspace of `V`. -/
abbrev openSubspaceRestrict (V U : OpenSubspaces B S hS X.1) :
    OpenSubspaces B S hS (openSubspace B S hS X V).1 :=
  ⟨U.1.preimage V.1.ι, isOpenSubspace_preimage B S hS V.1.ι U.1 X.2 V.2.1 U.2⟩

/-- The intersection `Z ∩ V` of a closed subspace with an open subspace of `X`, as a closed subspace
of `V`. -/
abbrev closedSubspaceRestrict (V : OpenSubspaces B S hS X.1)
    (Z : ClosedSubspaces B S hS X.1) : ClosedSubspaces B S hS (openSubspace B S hS X V).1 :=
  ⟨Z.1.preimage V.1.ι, isClosedSubspace_preimage B S hS V.1.ι Z.1 X.2 V.2.1 Z.2⟩

end Restriction

variable {B S hS}

/-- Let `f : X' ⟶ X` be the blowup of `X` in `Z`, and `V ⊆ X` an open subspace.  Then the base
change of `f` to `V` is the blowup of `V` in `Z ∩ V`. -/
@[stacks 086D "the restriction of a blowup to an open subspace"]
theorem IsBlowupAlong.exists_restrictionToOpen {X X' : AlgebraicSpaces B S hS} {f : X' ⟶ X}
    (V : OpenSubspaces B S hS X.1) (Z : ClosedSubspaces B S hS X.1)
    (hf : IsBlowupAlong B S hS Z f) :
    ∃ (P : AlgebraicSpaces B S hS) (p : P ⟶ openSubspace B S hS X V) (q : P ⟶ X'),
      IsPullback p q (openSubspaceι B S hS X V) f ∧
        IsBlowupAlong B S hS (closedSubspaceRestrict B S hS X V Z) p := by
  have hsq := AlgebraicSpaces.isPullback_fiberProduct B S hS (openSubspaceι B S hS X V) f
  exact ⟨_, _, _, hsq, isBlowupAlong_preimage_of_isPullback_of_isFlat
    (isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS V.2.2)) hf hsq⟩

end AlgebraicGeometry.Space

end
