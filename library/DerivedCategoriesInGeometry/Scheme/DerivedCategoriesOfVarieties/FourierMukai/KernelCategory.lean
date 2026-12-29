/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/FourierMukai/KernelCategory.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BaseChangeUnitSingle
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedVarieties.FourierMukai.ProjectionFormulaDischarged
public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.DiagonalKernel
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.RegularImmersion
public import SchemeTheory.Divisors.SyntomicIntoSmooth
public import SchemeTheory.MoreOnMorphisms.Perfect.PerfectClosedImmersion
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
public import Preliminaries.ModulesOnSites.Sheaf.PullbackStalkMate
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeIndependence.ComparisonEquations
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalkCharacterization
public import Preliminaries.Categories.Adjunction.MateOfUnitSquare
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionUnconditional
public import Preliminaries.DerivedCategories.DerivedCategory.ExactDerivedHomologyComposition
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalkCompositionAssembly
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.DiagonalKernelIdentity
public import Preliminaries.CohomologyOfSheaves.DerivedQCoh.StructureSheafAsADerivedUnit
public import Preliminaries.CohomologyOnSites.DerivedTensor.BraidingNatIso
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaDerived
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionAssociativity
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DerivedCategories.DerivedGlobalSections
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import SchemeTheory.Varieties.Defs.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Algebra.Field.ULift
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Perfect
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.AlgebraicGeometry.Limits
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.DegreeOneFlasqueVanishing
public import Preliminaries.Injectives.Sheaves.Cohomology.Leray.LowDegreeSequence
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.Topology.Sheaves.AddCommGrpCat
public import Mathlib.Topology.Sheaves.LocallySurjective
public import SchemeTheory.AlgebraicCurves.GlueingSquishing.GlueingPicardSequence
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.DualNumber
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Limits
public import Mathlib.Topology.Sheaves.Skyscraper
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.RingTheory.Derivation.Basic
public import SchemeTheory.PicardSchemesOfCurves.GaloisDescent.Pullback
public import SchemeTheory.Varieties.PicSurjectiveFinite.Basic
public import SchemeTheory.Varieties.ProperGeomConnected.Basic
public import Preliminaries.CohomologyOfSheaves.Torsors.GeneratorsOfARankOneModule
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Topology.Sheaves.Forget
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.LimitsOfSchemes.DerivedFunctorAdditive
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Data.Set.Function
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Preliminaries.MoreOnAlgebra.ExtendScalars.DerivedHomology
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Module.Shrink
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RingTheory.Dualizing.DerivedTorsion
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.RightAdjoint
public import SchemeTheory.LocalCohomology.BaseChange.Coreflection
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Coreflection
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.Iso
public import Preliminaries.MoreOnAlgebra.KFlat.LargeUniverse
public import Preliminaries.MoreOnAlgebra.LocalCohomology.LocalizationTriangle.CechExact
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Support
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.MoreOnAlgebra.FlatBaseChange
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Order.SuccPred.Int
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.Category.ModuleCat.Products
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Ext
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.DirectSum.Module
public import SchemeTheory.LocalCohomology.LowDegree.ExactSequence
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaUnitKFlat
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.BoundedCoherent
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.LocallyNoetherian
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherentKernel.Basic
public import SchemeTheory.ConstructionsOfSchemes.DevissageNoetherian.EmptySupportVanishing
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import SchemeTheory.MorphismsOfSchemes.Flat.IsoTransport
public import SchemeTheory.CohomologyOfSchemes.Morphisms.Proper.ProperClosedSubset
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Comparison
public import Preliminaries.CohomologyOfSheaves.Perfect.TorDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.DerivedScalarRestriction
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.PullbackPushforwardAdjunction
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PseudoCoherentAndFiniteTorDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.LocallyFiniteCohomology
public import Preliminaries.CohomologyOfSheaves.Perfect.PseudoCoherentComplex.RestrictHomology
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.SheavesOfModules.TensorCoherence.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.StalkExactness
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.SupportSection
public import Preliminaries.SheavesOfModules.Colimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.DerivedSymmetryAndUnit
public import Preliminaries.CohomologyOfSheaves.MayerVietorisAndLimits.InverseSystemsOnASpace
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TensorProduct
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.PerfectBoundedCoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectTriangulated
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.BasicProperties
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
public import Preliminaries.CohomologyOnSites.DerivedTensor.BoundedAbove
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedCharacterization
public import Preliminaries.CohomologyOfSheaves.TriangleLemmas
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectProperPushforward
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Affine

/-!
# The category of Fourier-Mukai kernels

Let `S` be a scheme. Section 0G0F of the source builds a category with

1. objects the proper smooth schemes over `S`;
2. morphisms from `X` to `Y` the isomorphism classes of objects of `D_perf(𝒪_{X ×_S Y})`;
3. composition of the class of `K` on `X ×_S Y` and the class of `K'` on `Y ×_S Z` the class of
   the convolution `R pr_{13,*}(L pr_{12}^*K ⊗^𝐋 L pr_{23}^*K')`, which is perfect;
4. identity of `X` the class of `Δ_{X/S,*}𝒪_X`, which is perfect.

This file assembles that category out of its four clauses.

## Implementation notes

*What is proved here.* Clauses (1), (2) and (4), the unit laws (which the source omits) and
associativity (the source's five-step chain, `AlgebraicGeometry.fourierMukaiConvolutionAssocIso`)
are all proved with no hypothesis beyond the source's. The perfectness claim of clause (3), that
`R pr_{13,*}(L pr_{12}^*K ⊗^𝐋 L pr_{23}^*K')` is perfect, is the binder `hconv` of
`AlgebraicGeometry.FourierMukaiKernelObj.categoryOf`; it is proved over an arbitrary base, from
[Stacks, Tag 0B91], as `AlgebraicGeometry.FourierMukaiKernelObj.isPerfect_convolution`
(`FourierMukai/ConvolutionPerfectGeneral.lean`), and the category of [Stacks, Tag 0G0F] is
`AlgebraicGeometry.FourierMukaiKernelObj.category` (`FourierMukai/KernelCategoryInstance.lean`),
where the tag is registered.

## References

* [Stacks Project, Tag 0B91](https://stacks.math.columbia.edu/tag/0B91)
* [Stacks Project, Tag 09RF](https://stacks.math.columbia.edu/tag/09RF)
* [Stacks Project, Tag 0G0F](https://stacks.math.columbia.edu/tag/0G0F)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.DerivedTensor.RingedSite
open DCAG.Cohomology.PerfectComplexes (IsPerfect)

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

/-! ### Convolution on isomorphism classes -/

section Congr

variable {S X Y Z : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (h : Z ⟶ S)

/-- A perfect object has quasi-coherent cohomology sheaves. -/
theorem isQCohAll_of_isPerfect {W : Scheme.{u}} {K : DerivedCategory W.Modules}
    (hK : IsPerfect (X := W.toRingedSpace) K) : IsQCohAll K :=
  PerfectApproximation.isQuasicoherent_homology_of_isPerfect W K hK

end Congr

end AlgebraicGeometry

end
