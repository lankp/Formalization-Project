/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AdmissibleBlowupSeparation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineFlatChartDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowup
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupIsomorphismOffCentre
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupUniversalLift
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierComplement
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.CoproductSummands
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClopenPointSetDecomposition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleLocallyRinged
public import Preliminaries.ModulesOnSites.Sheaf.FinitePresentationSections
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall
public import SchemeTheory.Descent.AffineOpenEtaleLocal
public import SchemeTheory.Divisors.IdealSheafSections
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.PreimagePointSet
import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.ReducedClosedSubspace
import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothLocalAtSource
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RelativeDimension
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImagePoints
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DiagonalProperTFAE
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.RelativeDiagonalMonomorphism
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Chow.IntegralClosedSubspaceMaps
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianPoints
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
import Preliminaries.Categories.FiberedCategory.CategoryOfElements
import Preliminaries.Categories.FiberedCategory.IdentityFunctor
import Preliminaries.Categories.FiberedInGroupoids.Split
import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
import Preliminaries.MoreOnAlgebra.BaseChange
import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibre
import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale

/-!
# The complement of the exceptional divisor is dense

A scheme-theoretically dense subspace of an algebraic space is dense on points. For a blowup
`b : X' ⟶ X` in a closed subspace `Z` with open complement `W`, the inverse image of `W` is the
complement of the exceptional divisor and is scheme-theoretically dense in `X'`.

## Main results

* `AlgebraicGeometry.Space.dense_subspacePointSet_of_isSchemeTheoreticallyDense`:
  scheme-theoretically dense subspaces are dense on points.
* `AlgebraicGeometry.Space.isSchemeTheoreticallyDense_preimage_of_isBlowupAlong`: the complement of
  the centre is scheme-theoretically dense in the blowup.

## References

* [Stacks Project, Tag 085T](https://stacks.math.columbia.edu/tag/085T)
* [Stacks Project, Tag 083S](https://stacks.math.columbia.edu/tag/083S)
* [Stacks Project, Tag 0834](https://stacks.math.columbia.edu/tag/0834)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Scheme-theoretic density implies density on points -/

/-- An open subspace which contains no point of a scheme-theoretically dense subspace is empty. -/
private theorem subspacePointSet_eq_empty_of_isSchemeTheoreticallyDense
    {X : AlgebraicSpaces B S hS} {U : Subfunctor X.1}
    (hU : IsSchemeTheoreticallyDense B S hS U) {G : Subfunctor X.1}
    (hG : IsOpenSubspace B S hS G)
    (hGU : subspacePointSet B S hS G.toFunctor (U.preimage G.ι) = ∅) :
    subspacePointSet B S hS X.1 G = ∅ := by
  have hempty : IsEmpty (points B S hS (U.preimage G.ι).toFunctor) :=
    Set.range_eq_empty_iff.mp hGU
  have htop : (⊤ : Subfunctor G.toFunctor)
      ≤ (⊥ : Subfunctor G.toFunctor).sheafify (BigFppfOver.topology B S hS) := by
    rw [← hU hG.1 G.ι (isEtale_of_isOpenImmersion B S hS hG.2)]
    exact schemeTheoreticImageSubfunctor_le_sheafify_bot_of_isEmpty_points B S hS
      (U.preimage G.ι).ι hG.1 hempty
  have huniv : (Set.univ : Set (points B S hS G.toFunctor)) = ∅ := by
    rw [← range_pointsMap_ι_openSubspaceOfPoints B S hS (F := G.toFunctor) Set.univ]
    refine range_pointsMap_ι_eq_empty_of_le_sheafify_bot B S hS ?_
    rw [openSubspaceOfPoints_univ]
    exact htop
  exact Set.range_eq_empty_iff.mpr (Set.univ_eq_empty_iff.mp huniv)

/-- The set of points of a scheme-theoretically dense subspace is dense. -/
theorem dense_subspacePointSet_of_isSchemeTheoreticallyDense {X : AlgebraicSpaces B S hS}
    (U : Subfunctor X.1) (hU : IsSchemeTheoreticallyDense B S hS U) :
    Dense (subspacePointSet B S hS X.1 U) := by
  refine dense_iff_closure_eq.mpr (Set.compl_empty_iff.mp ?_)
  have hGrange : subspacePointSet B S hS X.1 (openSubspaceOfPoints B S hS X.1
      (closure (subspacePointSet B S hS X.1 U))ᶜ)
      = (closure (subspacePointSet B S hS X.1 U))ᶜ :=
    range_pointsMap_ι_openSubspaceOfPoints B S hS _
  have hGU : subspacePointSet B S hS (openSubspaceOfPoints B S hS X.1
      (closure (subspacePointSet B S hS X.1 U))ᶜ).toFunctor
      (U.preimage (openSubspaceOfPoints B S hS X.1
        (closure (subspacePointSet B S hS X.1 U))ᶜ).ι) = ∅ := by
    rw [subspacePointSet_preimage]
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    exact hGrange.le (Set.mem_range_self x) (subset_closure hx)
  exact hGrange.symm.trans (subspacePointSet_eq_empty_of_isSchemeTheoreticallyDense B S hS hU
    (isOpenSubspace_openSubspaceOfPoints B S hS X.2
      (closure (subspacePointSet B S hS X.1 U))ᶜ isClosed_closure.isOpen_compl) hGU)

/-! ### The complement of the exceptional divisor -/

variable {B S hS}

/-- If the points of a closed subspace `Z` are the complement of those of an open subspace `W`, then
the inverse image of `W` along a morphism is the open complement of the inverse image of `Z`. -/
theorem preimage_eq_openComplement_preimage {X X' : AlgebraicSpaces B S hS}
    (W : OpenSubspaces B S hS X.1) (Z : ClosedSubspaces B S hS X.1) (b : X' ⟶ X)
    (hZ : subspacePointSet B S hS X.1 Z.1 = (subspacePointSet B S hS X.1 W.1)ᶜ) :
    W.1.preimage b.hom = openComplement B S hS (Z.1.preimage b.hom) := by
  have hWopen : IsOpenSubspace B S hS (W.1.preimage b.hom) :=
    isOpenSubspace_preimage B S hS b.hom W.1 X.2 X'.2 W.2
  have hCopen : IsOpenSubspace B S hS (openComplement B S hS (Z.1.preimage b.hom)) :=
    isOpenSubspace_openComplement B S hS X'.2 _
      (isClosedSubspace_preimage B S hS b.hom Z.1 X.2 X'.2 Z.2)
  have hcompl : subspacePointSet B S hS X'.1 (openComplement B S hS (Z.1.preimage b.hom))
      = (subspacePointSet B S hS X'.1 (Z.1.preimage b.hom))ᶜ :=
    range_pointsMap_ι_openComplement B S hS _
  have hpts : subspacePointSet B S hS X'.1 (openComplement B S hS (Z.1.preimage b.hom)) =
      subspacePointSet B S hS X'.1 (W.1.preimage b.hom) := by
    rw [hcompl, subspacePointSet_preimage, subspacePointSet_preimage, hZ,
      Set.preimage_compl, compl_compl]
  exact le_antisymm (le_of_range_pointsMap_ι_subset B S hS hCopen hpts.ge)
    (le_of_range_pointsMap_ι_subset B S hS hWopen hpts.le)

/-- Let `b : X' ⟶ X` be a blowup of `X` in a closed subspace `Z` whose points are the complement of
those of an open subspace `W`. Then the inverse image of `W` is scheme-theoretically dense in
`X'`. -/
theorem isSchemeTheoreticallyDense_preimage_of_isBlowupAlong {X X' : AlgebraicSpaces B S hS}
    (W : OpenSubspaces B S hS X.1) (Z : ClosedSubspaces B S hS X.1) {b : X' ⟶ X}
    (hb : IsBlowupAlong B S hS Z b)
    (hZ : subspacePointSet B S hS X.1 Z.1 = (subspacePointSet B S hS X.1 W.1)ᶜ) :
    IsSchemeTheoreticallyDense B S hS (W.1.preimage b.hom) := by
  rw [preimage_eq_openComplement_preimage W Z b hZ]
  exact isSchemeTheoreticallyDense_openComplement_of_isEffectiveCartierDivisor B S hS X'
    ⟨Z.1.preimage b.hom, isClosedSubspace_preimage B S hS b.hom Z.1 X.2 X'.2 Z.2⟩
    hb.isPullbackDefined

end AlgebraicGeometry.Space

end
