/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/BlowupBaseChange/CartierTwistedInverseImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QcqsCompactGeneration
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.EffectiveCartierIdealDualTensor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedImmersionRightAdjointSheafHom
public import Preliminaries.Tags.StacksAttribute
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportDerived
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.EffectiveCartierDerivedSheafHom
public import Preliminaries.SheavesOfModules.ClosedPushforward.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomBaseChange.Conservative
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportDerivedInternalHomBifunctor
public import SchemeTheory.Divisors.DivisorInvertibleSheaf
public import SchemeTheory.Divisors.IdealSheafSequence.Basic
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedSheafHomExactness
public import Preliminaries.CohomologyOfSheaves.InternalHom.InternalHomSheafUnitEvaluation
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.LocallyFiniteFreeSummandDerivedHom
public import Preliminaries.CohomologyOfSheaves.InternalHom.StrictlyPerfectHomRepresentation
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexIntoASingleComplex
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexComparisonNaturality
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.InternalHomTermwiseSplit
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleEquivalence
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Preliminaries.Categories.Monoidal.InvertibleObject
public import Preliminaries.Categories.Monoidal.InvertibleObjectDual
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexCompositionComparison
public import Preliminaries.CohomologyOfSheaves.InternalHom.InternalHomSheafFromStructureSheaf
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportKInjective
public import Preliminaries.Categories.Localization.MapHomotopyCategoryAdjunctionCounit
public import Preliminaries.CohomologyOnSites.InternalHom.FromTheStructureSheaf
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensorUnitors
public import Preliminaries.SheavesOfModules.Duality.ProjectionFormulaUnit
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportPushforwardInternalHom
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomMapLeftConjugate
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackModulesComp
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnit
public import Preliminaries.ModulesOnSites.InternalHomAndFlatness.ExtensionByZeroTensor
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensor
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
public import Preliminaries.ModulesOnSites.Sheaf.TensorHomAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Preliminaries.SitesAndSheaves.SlicePost.Pushforward
public import Preliminaries.SitesAndSheaves.SlicePost.Continuous
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.LocallyCartesianClosed.Over
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.SitesAndSheaves.Localization.SheavesOverRepresentable
public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import Preliminaries.SitesAndSheaves.SlicePost.MorphismOfSitesGeneral
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageAdjunction
public import Preliminaries.ModulesOnSites.LocalizationRingedSites.Morphism
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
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
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.AdjunctionForget
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.RingedToposComp
public import Preliminaries.ModulesOnSites.Sites.RingedLocalization.FlatPullbackExact
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafBraidingSections
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportQuasicoherent
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.RingedSiteComparison
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedComposition
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.InternalHomComplexQuasiIso
public import Preliminaries.CohomologyOfSheaves.DerivedQCoh.StructureSheafAsADerivedUnit
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormula
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaDerived
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftUnitorNaturality
public import Preliminaries.CohomologyOnSites.DerivedTensor.Associativity
public import Preliminaries.CohomologyOnSites.DerivedTensor.DerivedSymmetryAndUnit
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorSheafHomAdjunctionSlot
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorHomDiagonal
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Preliminaries.CohomologyOfSheaves.BaseChange.TorIndependence.DerivedStalk
public import Preliminaries.CohomologyOfSheaves.Perfect.DerivedStalk.ClosedImmersionPushforward
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChangeTorAmplitude
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.Basic
public import SchemeTheory.MoreOnFlatness.StalkIdealSheaf
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkSpellingFunctorBridge
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsComp
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsRingIso
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.KFlatResolvingDatum
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.ClosedQuotient
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AlgebraicGeometry.DerivedQCoh.Basic
public import SchemeTheory.MoreOnMorphisms.Morphisms.PseudoCoherent
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.BoundedBelowOnARingedSpace
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorHomDiagonalModels
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.InternalHom.DerivedTensorHomDiagonalPseudoCoherent
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsOnDerivedObjects
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.LocalTorAmplitude
public import Preliminaries.CohomologyOnSites.DerivedTensor.ConstraintNaturality
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedImmersionRightAdjointSheafHomLocallySmall
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.EffectiveCartierAdjunctionModule
public import SchemeTheory.ResolutionOfSurfaces.Duality.ExceptionalDualizingSheafIdentification
public import Preliminaries.SheavesOfModules.Blowup.TwistFlatness
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveHomologySplitting

/-!
# The twisted inverse image of an invertible module along an effective Cartier divisor

Let `W` be a locally Noetherian, quasi-compact and quasi-separated scheme, `i : D ⟶ W` the closed
immersion of an effective Cartier divisor with normal sheaf `𝒩 = i^*𝒪_W(D)`, and `G` an invertible
`𝒪_W`-module. The right adjoint `i^×` of `Ri_* : D_QCoh(𝒪_D) ⥤ D_QCoh(𝒪_W)` satisfies

`i^×(G[1]) ≅ R𝓗om(𝒪_D, G[1]) ≅ Li^*(G[1]) ⊗^L 𝒩[-1] ≅ (𝒩 ⊗ i^*G)[0]`,

an invertible `𝒪_D`-module placed in degree zero. This is the computation used in
[Stacks, Example 0AAC], from [Stacks, Tag 0A9X] and [Stacks, Tag 0AA4].

## Main results

* `DCAG.Duality.nonempty_derivedSheafHomExactSupport_single_iso_standard`:
  `R𝓗om(𝒪_D, G[0]) ≅ (𝒩 ⊗ i^*G)[-1]` at the standard model of the derived categories.
* `DCAG.Duality.nonempty_derivedSheafHomExactSupport_single_iso`: the same at the locally
  small model.

## The proof

By [Stacks, Tag 0AA4], `Ri_* R𝓗om(𝒪_D, G[0]) ≅ G[0] ⊗^L (i_*𝒩)[-1]`, and since `G[0]` is K-flat
the right-hand side is `(G ⊗ i_*𝒩)[-1]`. As `i_*` is exact and faithful, `R𝓗om(𝒪_D, G[0])` has
cohomology only in degree `1`, where it is `𝒩 ⊗ i^*G` by the adjunction formula for modules. This
is carried from the standard model to the locally small one by the comparison equivalence, and
[Stacks, Tag 0A9X] identifies `i^×` with `R𝓗om(𝒪_D, -)` on the bounded below object `G[1]`; the
shift by one is moved through `R𝓗om(𝒪_D, -)`, a right adjoint of a functor commuting with shifts.

## References

* [Stacks Project, Example 0AAC](https://stacks.math.columbia.edu/tag/0AAC)
* [Stacks Project, Tag 0A9X](https://stacks.math.columbia.edu/tag/0A9X)
* [Stacks Project, Tag 0AA4](https://stacks.math.columbia.edu/tag/0AA4)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RingedSpaceModuleAdjunction
open DCAG.AlgebraicGeometry.ProjPolyChart

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.Duality

variable {W : Scheme.{u}} (D : W.IdealSheafData) [DCAG.Divisors.IsEffectiveCartierDivisor D]

/-- **`R𝓗om(𝒪_D, G[0]) ≅ (𝒩 ⊗ i^*G)[-1]` at the standard model**, for an invertible `G`. After
`Ri_*` the left-hand side is `G[0] ⊗^L (i_*𝒩)[-1]` by [Stacks, Tag 0AA4], which is concentrated in
degree `1` because `G[0]` is K-flat; `i_*` is exact and faithful, so `R𝓗om(𝒪_D, G[0])` has
cohomology in degree `1` only, where it is `𝒩 ⊗ i^*G` by the module-level adjunction formula. -/
theorem nonempty_derivedSheafHomExactSupport_single_iso_standard (G : W.Modules)
    [DCAG.Ample.IsInvertibleModule W G] :
    Nonempty ((DCAG.Divisors.closedQuotient D).derivedSheafHomExactSupport.obj
        ((@DerivedCategory.singleFunctor _ _ _ (HasDerivedCategory.standard W.Modules) 0).obj G) ≅
      (@DerivedCategory.singleFunctor _ _ _ (HasDerivedCategory.standard D.subscheme.Modules) 1).obj
        (((DCAG.SheafOfModules.Tensor.sheafTensor
            (DCAG.SheafOfModules.ringedSite D.subscheme.sheaf).O).obj
          ((Scheme.Modules.pullback D.subschemeι).obj (DCAG.Divisors.divisorSheaf D))).obj
        ((Scheme.Modules.pullback D.subschemeι).obj G))) := by
  let Q := DCAG.Divisors.closedQuotient D
  let : HasDerivedCategory W.Modules := HasDerivedCategory.standard W.Modules
  let : HasDerivedCategory D.subscheme.Modules := HasDerivedCategory.standard D.subscheme.Modules
  let : HasDerivedCategory (SheafOfModules.{u} (structureSheafRing Q.X)) :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory (SheafOfModules.{u} (structureSheafRing Q.Z)) :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory
      (RingedSite.Modules.{u, u, u} (DCAG.SheafOfModules.ringedSite W.sheaf)) :=
    HasDerivedCategory.standard _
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
  have hA : ∀ j : ℤ, j ≠ 1 →
      IsZero ((DerivedCategory.homologyFunctor D.subscheme.Modules j).obj A) := by
    intro j hj
    have h1 : IsZero ((DerivedCategory.homologyFunctor _ j).obj
        ((modulePushforward Q.i).mapDerivedCategory.obj A)) :=
      (DerivedCategory.Plus.isZero_homologyFunctor_singleFunctor_obj _ hj).of_iso
        ((DerivedCategory.homologyFunctor _ j).mapIso e₁)
    have h2 : IsZero ((modulePushforward Q.i).obj
        ((DerivedCategory.homologyFunctor D.subscheme.Modules j).obj A)) :=
      h1.of_iso (((modulePushforward Q.i).mapDerivedCategoryHomologyFunctorIso j).app A).symm
    exact (IsZero.iff_id_eq_zero _).2 ((modulePushforward Q.i).map_injective (h2.eq_of_src _ _))
  obtain ⟨e₂⟩ := DerivedCategory.nonempty_iso_singleFunctor_homologyFunctor_of_isZero A 1 hA
  obtain ⟨e₃⟩ := DCAG.Divisors.nonempty_homologyOne_derivedSheafHomExactSupport_iso D G
  exact ⟨e₂ ≪≫ (DerivedCategory.singleFunctor _ 1).mapIso e₃⟩

/-- **`R𝓗om(𝒪_D, G[0]) ≅ (𝒩 ⊗ i^*G)[-1]` at the locally small model**, for an invertible `G`:
`DCAG.Duality.nonempty_derivedSheafHomExactSupport_single_iso_standard` carried across the
comparison equivalence of the two models, which matches the two right derived functors of sheaf
Hom with exact support and the two placements of a module in a single degree. -/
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
  refine ⟨(DCAG.DerivedModel.modelEquiv hLSE hstdE).fullyFaithfulFunctor.preimageIso ?_⟩
  exact (DCAG.Duality.AnyModel.derivedSheafHomExactSupportModelIso Q hLSX hLSE hstdX hstdE).app
      _ ≪≫
    (@DCAG.Duality.AnyModel.derivedSheafHomExactSupport Q hstdX hstdE).mapIso
      ((DCAG.DerivedModel.modelSingleFunctorIso hLSX hstdX 0).app G) ≪≫ estd ≪≫
    ((DCAG.DerivedModel.modelSingleFunctorIso hLSE hstdE 1).app _).symm

end DCAG.Duality
