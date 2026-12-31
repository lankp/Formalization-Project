/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/BlowupBaseChange/CartierTwistedInverseImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Sheaves.ClosedImmersion.StalkRingMapSurjective
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkSpellingFunctorBridge
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.MoreMorphisms.SteinFactorization.NormalBase
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.InternalHom.DerivedTensorHomDiagonalPseudoCoherent
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Curves.VanishingResults.DualizingSheafDuality
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.EffectiveCartierAdjunctionModule
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.AffineRightAdjointDerivedHom
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.Composition
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.CohenMacaulayRings
public import Preliminaries.Categories.Localization.MapHomotopyCategoryAdjunctionCounit
public import Preliminaries.Categories.Monoidal.InvertibleObjectDual
public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbedding
public import Preliminaries.CohomologyOfSheaves.DerivedQCoh.StructureSheafAsADerivedUnit
public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.InternalHomComplex
public import Preliminaries.CohomologyOfSheaves.InternalHom.InternalHomSheafUnitEvaluation
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.RingedSiteComparison
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.OnARingedSpace
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Restriction
public import Preliminaries.CohomologyOnSites.DerivedTensor.Associativity
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftUnitorNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorHomAdjunction
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexTerms
public import Preliminaries.CohomologyOnSites.InternalHom.TermwiseSplitShortExact
public import Preliminaries.CohomologyOnSites.PseudoCoherent.LocalNature
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexIntoASingleComplex
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveHomologySplitting
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensor
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackModulesComp
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnit
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafBraidingSections
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ExactEquivalence
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.TorIndependentBaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTotalComp
public import Preliminaries.SheavesOfModules.Blowup.TwistFlatness
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.ResolutionOfSurfaces.Duality.ExceptionalDualizingSheafIdentification

/-!
# Derived sheaf Hom from an effective Cartier divisor into an invertible module

Let `i : D ⟶ W` be the closed immersion of an effective Cartier divisor with normal sheaf `𝒩 = i^*
𝒪_W(D)`, and let `G` be an invertible `𝒪_W`-module.  Then `R𝓗om(𝒪_D, G) ≅ (𝒩 ⊗ i^* G)[-1]` in
`D(𝒪_D)`.  This is used in [Stacks, Example 0AAC].

## Main results

* `DCAG.Duality.nonempty_derivedSheafHomExactSupport_single_iso_standard`: the isomorphism at the
  standard model of the derived categories.
* `DCAG.Duality.nonempty_derivedSheafHomExactSupport_single_iso`: the same at the locally small
  model.

## References

* [Stacks Project, Tag 0AA4](https://stacks.math.columbia.edu/tag/0AA4)
* [Stacks Project, Tag 0AAC](https://stacks.math.columbia.edu/tag/0AAC)
-/

@[expose] public noncomputable section

-- The locally small derived categories, which are not global instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RingedSpaceModuleAdjunction
open DCAG.AlgebraicGeometry.ProjPolyChart

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.Duality

variable {W : Scheme.{u}} (D : W.IdealSheafData) [DCAG.Divisors.IsEffectiveCartierDivisor D]

section Standard

attribute [local instance 10000] HasDerivedCategory.standard

omit [DCAG.Divisors.IsEffectiveCartierDivisor D] in
/-- Let `i : D ⟶ W` be the inclusion and `A` a complex on `D`.  If `i_* A` has cohomology only in
degree `1`, then so has `A`. -/
private theorem nonempty_iso_singleFunctor_one_of_pushforward_iso
    (A : DerivedCategory D.subscheme.Modules) {N : W.Modules}
    (e : (modulePushforward (DCAG.Divisors.closedQuotient D).i).mapDerivedCategory.obj A ≅
      (DerivedCategory.singleFunctor W.Modules 1).obj N) :
    Nonempty (A ≅ (DerivedCategory.singleFunctor D.subscheme.Modules 1).obj
      ((DerivedCategory.homologyFunctor D.subscheme.Modules 1).obj A)) := by
  let i := (DCAG.Divisors.closedQuotient D).i
  refine DerivedCategory.nonempty_iso_singleFunctor_homologyFunctor_of_isZero A 1 fun j hj ↦ ?_
  have h : IsZero ((modulePushforward i).obj
      ((DerivedCategory.homologyFunctor D.subscheme.Modules j).obj A)) :=
    ((DerivedCategory.Plus.isZero_homologyFunctor_singleFunctor_obj _ hj).of_iso
      ((DerivedCategory.homologyFunctor _ j).mapIso e)).of_iso
        (((modulePushforward i).mapDerivedCategoryHomologyFunctorIso j).app A).symm
  exact (IsZero.iff_id_eq_zero _).2 ((modulePushforward i).map_injective (h.eq_of_src _ _))

/-- `R𝓗om(𝒪_D, G) ≅ (𝒩 ⊗ i^* G)[-1]` at the standard model of the derived categories, for an
invertible module `G` and the normal sheaf `𝒩` of an effective Cartier divisor `D` ([Stacks, Tag
0AA4]). -/
theorem nonempty_derivedSheafHomExactSupport_single_iso_standard (G : W.Modules)
    [DCAG.Ample.IsInvertibleModule W G] :
    Nonempty ((DCAG.Divisors.closedQuotient D).derivedSheafHomExactSupport.obj
        ((DerivedCategory.singleFunctor W.Modules 0).obj G) ≅
      (DerivedCategory.singleFunctor D.subscheme.Modules 1).obj
        (((DCAG.SheafOfModules.Tensor.sheafTensor
            (DCAG.SheafOfModules.ringedSite D.subscheme.sheaf).O).obj
          ((Scheme.Modules.pullback D.subschemeι).obj (DCAG.Divisors.divisorSheaf D))).obj
        ((Scheme.Modules.pullback D.subschemeι).obj G))) := by
  let Q := DCAG.Divisors.closedQuotient D
  let A := Q.derivedSheafHomExactSupport.obj ((DerivedCategory.singleFunctor W.Modules 0).obj G)
  let T := DCAG.SheafOfModules.canonicalDerivedTensorProduct
    (DCAG.SheafOfModules.ringedSite W.sheaf)
  let N' := (DCAG.Divisors.normalShortComplex D).X₃
  have hflat := DCAG.SheafOfModules.isFlat_of_isInvertible (X := W.toRingedSpace) G
    ‹DCAG.Ample.IsInvertibleModule W G›
  have hG : DCAG.SheafOfModules.IsKFlat (DCAG.SheafOfModules.ringedSite W.sheaf).O
      ((CochainComplex.singleFunctor _ 0).obj G) :=
    DCAG.SheafOfModules.KFlatResolution.kFlat_single_of_isFlat _ G hflat 0
  let := T.commShift_right ((DerivedCategory.singleFunctor _ 0).obj G)
  let e₁ : (modulePushforward Q.i).mapDerivedCategory.obj A ≅
      (DerivedCategory.singleFunctor _ 1).obj
        (((DCAG.SheafOfModules.Tensor.sheafTensor
          (DCAG.SheafOfModules.ringedSite W.sheaf).O).obj G).obj N') :=
    DCAG.Divisors.pushforwardDerivedSheafHomExactSupportTensorIso D _ ≪≫
      (T.tensor.obj ((DerivedCategory.singleFunctor _ 0).obj G)).mapIso
        (((DerivedCategory.singleFunctors _).shiftIso (-1) 1 0 (by ring)).app N').symm ≪≫
      ((T.tensor.obj ((DerivedCategory.singleFunctor _ 0).obj G)).commShiftIso (-1 : ℤ)).app _ ≪≫
      (shiftFunctor _ (-1 : ℤ)).mapIso (T.tensorSingleIso G N' hG) ≪≫
      ((DerivedCategory.singleFunctors _).shiftIso (-1) 1 0 (by ring)).app _
  obtain ⟨e₂⟩ := nonempty_iso_singleFunctor_one_of_pushforward_iso D A e₁
  obtain ⟨e₃⟩ := DCAG.Divisors.nonempty_homologyOne_derivedSheafHomExactSupport_iso D G
  exact ⟨e₂ ≪≫ (DerivedCategory.singleFunctor _ 1).mapIso e₃⟩

end Standard

/-- `R𝓗om(𝒪_D, G) ≅ (𝒩 ⊗ i^* G)[-1]` at the locally small model of the derived categories, for an
invertible module `G` and the normal sheaf `𝒩` of an effective Cartier divisor `D`. -/
theorem nonempty_derivedSheafHomExactSupport_single_iso (G : W.Modules)
    [DCAG.Ample.IsInvertibleModule W G] :
    Nonempty ((LocallySmall.derivedSheafHomExactSupport D.subschemeι).obj
        ((DerivedCategory.singleFunctor W.Modules 0).obj G) ≅
      (DerivedCategory.singleFunctor D.subscheme.Modules 1).obj
        (((DCAG.SheafOfModules.Tensor.sheafTensor
            (DCAG.SheafOfModules.ringedSite D.subscheme.sheaf).O).obj
          ((Scheme.Modules.pullback D.subschemeι).obj (DCAG.Divisors.divisorSheaf D))).obj
        ((Scheme.Modules.pullback D.subschemeι).obj G))) := by
  let Q := DCAG.Duality.closedQuotient D.subschemeι
  let hLSX : HasDerivedCategory.{u} (SheafOfModules.{u} (structureSheafRing Q.X)) :=
    inferInstance
  let hLSE : HasDerivedCategory.{u} (SheafOfModules.{u} (structureSheafRing Q.Z)) :=
    inferInstance
  let hstdX := HasDerivedCategory.standard (SheafOfModules.{u} (structureSheafRing Q.X))
  let hstdE := HasDerivedCategory.standard (SheafOfModules.{u} (structureSheafRing Q.Z))
  obtain ⟨estd⟩ := nonempty_derivedSheafHomExactSupport_single_iso_standard D G
  refine ⟨(Perfect.derivedEquivalence hLSE hstdE).fullyFaithfulFunctor.preimageIso ?_⟩
  exact (DCAG.Duality.AnyModel.derivedSheafHomExactSupportModelIso Q hLSX hLSE hstdX hstdE).app
      _ ≪≫
    (@DCAG.Duality.AnyModel.derivedSheafHomExactSupport Q hstdX hstdE).mapIso
      ((DCAG.DerivedModel.modelSingleFunctorIso hLSX hstdX 0).app G) ≪≫ estd ≪≫
    ((DCAG.DerivedModel.modelSingleFunctorIso hLSE hstdE 1).app _).symm

end DCAG.Duality
