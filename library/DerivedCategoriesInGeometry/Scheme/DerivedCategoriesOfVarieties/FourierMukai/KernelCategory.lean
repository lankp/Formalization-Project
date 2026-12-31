/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/FourierMukai/KernelCategory.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.ConvolutionAssociativity
public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.DiagonalKernel
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.RegularImmersion
public import SchemeTheory.Divisors.SyntomicIntoSmooth
public import SchemeTheory.MoreOnMorphisms.Perfect.PerfectClosedImmersion
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.DiagonalKernelUnit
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
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.SupportSection
public import Preliminaries.SheavesOfModules.Colimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.DerivedSymmetryAndUnit
public import Preliminaries.CohomologyOfSheaves.MayerVietorisAndLimits.InverseSystemsOnASpace
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TensorProduct
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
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
import Preliminaries.Tags.StacksAttribute

/-!
# The category of Fourier-Mukai kernels

Let `S` be a scheme. Section 0G0F of the source builds a category with

1. objects the proper smooth schemes over `S`;
2. morphisms from `X` to `Y` the isomorphism classes of objects of `D_perf(𝒪_{X ×_S Y})`;
3. composition of the class of `K` on `X ×_S Y` and the class of `K'` on `Y ×_S Z` the class of
   the convolution `R pr_{13,*}(L pr_{12}^*K ⊗^𝐋 L pr_{23}^*K')`, which is perfect;
4. identity of `X` the class of `Δ_{X/S,*}𝒪_X`, which is perfect.

This file assembles that category out of its four clauses.

## Main results

* `AlgebraicGeometry.fourierMukaiConvolutionCongr` — convolution respects isomorphisms of
  kernels, so it descends to isomorphism classes.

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

/-- **Convolution respects isomorphisms of kernels**: isomorphisms `K ≅ L` on `X ×_S Y` and
`K' ≅ L'` on `Y ×_S Z` induce an isomorphism `K' ∘ K ≅ L' ∘ L` of convolutions, each of the
three derived functors the convolution is built from being a functor. -/
def fourierMukaiConvolutionCongr {K L : DerivedCategory (pullback f g).Modules} (e : K ≅ L)
    {K' L' : DerivedCategory (pullback g h).Modules} (e' : K' ≅ L') :
    fourierMukaiConvolution f g h K K' ≅ fourierMukaiConvolution f g h L L' :=
  (dpush (fourierMukaiPr13 f g h)).mapIso
    (((derivedTensorProductFunctor _).mapIso
        ((dpull (fourierMukaiPr12 f g h)).mapIso e)).app
          ((dpull (fourierMukaiPr23 f g h)).obj K') ≪≫
      ((derivedTensorProductFunctor _).obj
        ((dpull (fourierMukaiPr12 f g h)).obj L)).mapIso
          ((dpull (fourierMukaiPr23 f g h)).mapIso e'))

/-- A perfect object has quasi-coherent cohomology sheaves. -/
theorem isQCohAll_of_isPerfect {W : Scheme.{u}} {K : DerivedCategory W.Modules}
    (hK : IsPerfect (X := W.toRingedSpace) K) : IsQCohAll K :=
  PerfectApproximation.isQuasicoherent_homology_of_isPerfect W K hK

end Congr

end AlgebraicGeometry

end
