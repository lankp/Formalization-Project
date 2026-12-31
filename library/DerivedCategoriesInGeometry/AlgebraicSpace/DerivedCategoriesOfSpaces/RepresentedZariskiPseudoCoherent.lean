/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/RepresentedZariskiPseudoCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DefiningIdealSheafKernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedSmallEtaleSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiModuleAdjunction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtalePseudoCoherentDescent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedPerfectPseudoCoherentTransport
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedZariskiDerivedEquivalence
public import Preliminaries.CohomologyOfSheaves.AffineCrossing
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.RingedSiteComparison
public import Preliminaries.CohomologyOnSites.PseudoCoherent.DistinguishedTriangles
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherenceAlongAnEquivalence
public import Preliminaries.CohomologyOnSites.PseudoCoherent.TriangulatedSubcategory
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.TorIndependentBaseChange
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MorphismsOfSchemes.AffineSpaceImmersion.Projective
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute

/-!
# Pseudo-coherent complexes on a scheme and on its small étale site

## Main results

* `AlgebraicGeometry.Space.isPseudoCoherentFrom_representedZariskiDerivedPullback_iff`,
  `AlgebraicGeometry.Space.isPseudoCoherent_representedZariskiDerivedPullback_iff`: a complex on a
  scheme is `m`-pseudo-coherent, or pseudo-coherent, if and only if its pullback to the small étale
  site is.

## References

* [Stacks Project, Tag 08HE](https://stacks.math.columbia.edu/tag/08HE)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public noncomputable section

attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (T : BigFppfOver B S hS)

/-- The equivalence between the small étale sites of a scheme and of its algebraic space is
continuous. -/
instance isContinuous_representedSmallEtaleEquivalence_functor_ringedSite :
    (representedSmallEtaleEquivalence B S hS T).functor.IsContinuous
      (smallEtaleRingedSite B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)).J
      (_root_.AlgebraicGeometry.smallEtaleRingedSite (associatedBigEtaleSite B)
        (representedScheme B S hS T) T.left.property).J :=
  isContinuous_representedSmallEtaleEquivalence_functor B S hS T

/-- The inverse of the equivalence between the small étale sites of a scheme and of its algebraic
space is continuous. -/
instance isContinuous_representedSmallEtaleEquivalence_inverse_smallEtaleRingedSite :
    (representedSmallEtaleEquivalence B S hS T).inverse.IsContinuous
      (_root_.AlgebraicGeometry.smallEtaleRingedSite (associatedBigEtaleSite B)
        (representedScheme B S hS T) T.left.property).J
      (smallEtaleRingedSite B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)).J :=
  isContinuous_representedSmallEtaleEquivalence_inverse B S hS T

/-- The functor `Lε^*` is the associated module on the small étale site of the scheme, followed by
the equivalence with the small étale site of its algebraic space. -/
def representedZariskiDerivedPullbackObjIso
    (E : DerivedCategory (representedScheme B S hS T).Modules) :
    (representedZariskiDerivedPullback B S hS T).obj E ≅
      (representedModulePushforward B S hS T).mapDerivedCategory.obj
        ((_root_.AlgebraicGeometry.SmallEtale.associatedModuleOfSheaf (associatedBigEtaleSite B)
          (representedScheme B S hS T)
          T.left.property).mapDerivedCategory.obj E) :=
  haveI := Functor.preservesZeroMorphisms_of_iso
    (representedZariskiModulePullbackAssociatedModuleIso B S hS T)
  (representedZariskiDerivedPullbackIso B S hS T).app E ≪≫
    (representedZariskiModulePullback
      B S hS T).mapDerivedCategory.mapIso
      (DerivedCategory.Q.objObjPreimageIso E).symm ≪≫
    (representedZariskiModulePullback
      B S hS T).mapDerivedCategoryFactors.app
      (DerivedCategory.Q.objPreimage E) ≪≫
    DerivedCategory.Q.mapIso
      ((NatIso.mapHomologicalComplex
          (representedZariskiModulePullbackAssociatedModuleIso
            B S hS T)
        (ComplexShape.up ℤ)).app (DerivedCategory.Q.objPreimage E)) ≪≫
    ((representedModulePushforward B S hS T).mapDerivedCategoryFactors.app
      (((_root_.AlgebraicGeometry.SmallEtale.associatedModuleOfSheaf (associatedBigEtaleSite B)
          (representedScheme B S hS T)
          T.left.property).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj (DerivedCategory.Q.objPreimage E))).symm ≪≫
    (representedModulePushforward B S hS T).mapDerivedCategory.mapIso
      (((_root_.AlgebraicGeometry.SmallEtale.associatedModuleOfSheaf (associatedBigEtaleSite B)
          (representedScheme B S hS T)
          T.left.property).mapDerivedCategoryFactors.app
          (DerivedCategory.Q.objPreimage E)).symm ≪≫
        (_root_.AlgebraicGeometry.SmallEtale.associatedModuleOfSheaf (associatedBigEtaleSite B)
          (representedScheme B S hS T)
          T.left.property).mapDerivedCategory.mapIso
          (DerivedCategory.Q.objObjPreimageIso E))

/-- A complex `E` on a scheme is `m`-pseudo-coherent if and only if its pullback `Lε^* E` to the
small étale site is. -/
theorem isPseudoCoherentFrom_representedZariskiDerivedPullback_iff
    (E : DerivedCategory (representedScheme B S hS T).Modules)
    (m : ℤ) :
    (smallEtaleRingedSite B S hS (yoneda.obj T)
      (isAlgebraicSpace_yoneda B S hS T)).IsPseudoCoherentFrom
        ((representedZariskiDerivedPullback B S hS T).obj E) m ↔
      RingedSpace.IsPseudoCoherentFrom
        (X := (representedScheme B S hS T).toRingedSpace) E m := by
  have h₁ : (smallEtaleRingedSite B S hS (yoneda.obj T)
        (isAlgebraicSpace_yoneda B S hS T)).IsPseudoCoherentFrom
          ((representedZariskiDerivedPullback B S hS T).obj E) m ↔
      (smallEtaleRingedSite B S hS (yoneda.obj T)
        (isAlgebraicSpace_yoneda B S hS T)).IsPseudoCoherentFrom
          ((representedModulePushforward B S hS T).mapDerivedCategory.obj
            ((_root_.AlgebraicGeometry.SmallEtale.associatedModuleOfSheaf (associatedBigEtaleSite B)
              (representedScheme B S hS T)
              T.left.property).mapDerivedCategory.obj E)) m :=
    ⟨fun h => RingedSite.isPseudoCoherentFrom_of_iso _ m h
        (representedZariskiDerivedPullbackObjIso T E).symm,
      fun h => RingedSite.isPseudoCoherentFrom_of_iso _ m h
        (representedZariskiDerivedPullbackObjIso T E)⟩
  have h₂ := RingedSite.isPseudoCoherentFrom_mapDerivedCategory_pushforwardEquivalenceOfIsIso_iff
    (X := smallEtaleRingedSite B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T))
    (Y := _root_.AlgebraicGeometry.smallEtaleRingedSite (associatedBigEtaleSite B)
      (representedScheme B S hS T) T.left.property)
    (hfun := isContinuous_representedSmallEtaleEquivalence_functor B S hS T)
    (hinv := isContinuous_representedSmallEtaleEquivalence_inverse B S hS T)
    (representedSmallEtaleEquivalence B S hS T) (representedStructureMap B S hS T)
    (hρ := isIso_representedStructureMap _ _ _ T)
    ((_root_.AlgebraicGeometry.SmallEtale.associatedModuleOfSheaf (associatedBigEtaleSite B)
      (representedScheme B S hS T)
      T.left.property).mapDerivedCategory.obj E) m
  have h₃ := _root_.AlgebraicGeometry.SmallEtale.isPseudoCoherentFromZariski_iff
    (associatedBigEtaleSite B) (representedScheme B S hS T)
    T.left.property E m
  have h₄ := RingedSpace.isPseudoCoherentFrom_ringedSite_iff
    (representedScheme B S hS T).toRingedSpace E m
  exact h₁.trans (h₂.trans (h₃.symm.trans h₄))

/-- A complex `E` on a scheme is pseudo-coherent if and only if its pullback `Lε^* E` to the small
étale site is. -/
theorem isPseudoCoherent_representedZariskiDerivedPullback_iff
    (E : DerivedCategory (representedScheme B S hS T).Modules) :
    (smallEtaleRingedSite B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)).IsPseudoCoherent
        ((representedZariskiDerivedPullback B S hS T).obj E) ↔
      RingedSpace.IsPseudoCoherent
        (X := (representedScheme B S hS T).toRingedSpace) E := by
  refine (RingedSite.isPseudoCoherent_iff_forall_isPseudoCoherentFrom _ _).trans
    (Iff.trans ?_ (RingedSpace.isPseudoCoherent_iff_forall E).symm)
  exact forall_congr' fun m => isPseudoCoherentFrom_representedZariskiDerivedPullback_iff T E m

end AlgebraicGeometry.Space

end
