/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/FourierMukai/ConvolutionPerfect.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Sheaves.ClosedImmersion.StalkRingMapSurjective
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkSpellingFunctorBridge
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalkCompositionAssembly
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.MoreMorphisms.PerfectMorphism.MayerVietorisTorDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Affine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeAffineTransport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeBridge
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorIndependentBaseChangeIso
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.DiagonalKernel
public import Preliminaries.Categories.Adjunction.MateOfUnitSquare
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExactAlongAnIsomorphism
public import Preliminaries.CohomologyOfSheaves.DerivedPullbackAlongOpenImmersion
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.DerivedPullbackOfKFlat
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ExactEquivalence
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.MoreOnFlatness.StalkIdealSheaf
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentThree.TorIndependenceBaseChange

/-!
# Perfect complexes under derived tensor product and direct image

What the convolution of perfect Fourier-Mukai kernels over a Noetherian base needs: the derived
tensor product of two perfect complexes is perfect, and so is the derived direct image of a perfect
complex along a flat proper morphism of finite presentation.

## Main results

* `AlgebraicGeometry.isPerfect_derivedTensor`: `A ⊗^𝐋 B` is perfect if `A` and `B` are.
* `AlgebraicGeometry.isPerfect_derivedPushforward_of_perfect_of_isProper`: `R p_* E` is perfect if
`E` is, for
  `p` flat, proper and of finite presentation over a Noetherian base.

## References

* [Stacks Project, Tag 09J5](https://stacks.math.columbia.edu/tag/09J5)
* [Stacks Project, Tag 0B6G](https://stacks.math.columbia.edu/tag/0B6G)
-/

@[expose] public noncomputable section

open AlgebraicGeometry.Scheme.Modules (derivedPushforward derivedTensor)
open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces hiding derivedPushforward
open DCAG.Cohomology.PerfectComplexes (IsPerfect)

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

/-- The derived tensor product of two perfect complexes on a scheme is perfect [Stacks, Tag 09J5].
-/
theorem isPerfect_derivedTensor {W : Scheme.{u}} (A B : DerivedCategory W.Modules)
    (hA : IsPerfect (X := W.toRingedSpace) A) (hB : IsPerfect (X := W.toRingedSpace) B) :
    IsPerfect (X := W.toRingedSpace) (((derivedTensor W).flip.obj B).obj A) :=
  RingedSpace.isPerfect_canonicalDerivedTensorProduct _ A B hA hB

/-- Let `p : V ⟶ W` be flat, proper and of finite presentation, with `W` Noetherian. The derived
direct image of a perfect complex along `p` is perfect [Stacks, Tag 0B6G]. -/
theorem isPerfect_derivedPushforward_of_perfect_of_isProper {V W : Scheme.{u}} (p : V ⟶
    W) [IsNoetherian W]
    [Flat p] [LocallyOfFinitePresentation p] [IsProper p] (E : DerivedCategory V.Modules)
    (hE : IsPerfect (X := V.toRingedSpace) E) :
    IsPerfect (X := W.toRingedSpace) ((derivedPushforward p).obj E) :=
  DCAG.AlgebraicGeometry.PerfectProperDirectImage.isPerfect_derivedPushforward_of_isPerfect p E hE

end AlgebraicGeometry
