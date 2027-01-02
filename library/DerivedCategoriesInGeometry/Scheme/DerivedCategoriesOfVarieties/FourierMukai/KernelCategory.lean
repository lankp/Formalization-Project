/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/FourierMukai/KernelCategory.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

import Preliminaries.Tags.StacksAttribute
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Affine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectProperPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.ConvolutionAssociativity
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.DiagonalKernelUnit
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.KernelVariableBox
public import SchemeTheory.Divisors.SyntomicIntoSmooth
public import SchemeTheory.MoreOnMorphisms.Perfect.TildeModel
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.RegularImmersion

/-!
# Perfect complexes have quasi-coherent cohomology

## Main results

* `AlgebraicGeometry.isQCohAll_of_isPerfect`: the cohomology sheaves of a perfect complex on a
  scheme are quasi-coherent.
-/

@[expose] public noncomputable section

open AlgebraicGeometry.Scheme.Modules (derivedPullback derivedPushforward)
open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces hiding derivedPullback derivedPushforward
open DCAG.DerivedTensor.RingedSite
open DCAG.Cohomology.PerfectComplexes (IsPerfect)

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

section Congr

variable {S X Y Z : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (h : Z ⟶ S)

/-- **Convolution respects isomorphisms of kernels**: isomorphisms `K ≅ L` on `X ×_S Y` and
`K' ≅ L'` on `Y ×_S Z` induce an isomorphism `K' ∘ K ≅ L' ∘ L` of convolutions, each of the
three derived functors the convolution is built from being a functor. -/
def fourierMukaiConvolutionCongr {K L : DerivedCategory (pullback f g).Modules} (e : K ≅ L)
    {K' L' : DerivedCategory (pullback g h).Modules} (e' : K' ≅ L') :
    fourierMukaiConvolution f g h K K' ≅ fourierMukaiConvolution f g h L L' :=
  (derivedPushforward (fourierMukaiPr13 f g h)).mapIso
    (((derivedTensorProductFunctor _).mapIso
        ((derivedPullback (fourierMukaiPr12 f g h)).mapIso e)).app
          ((derivedPullback (fourierMukaiPr23 f g h)).obj K') ≪≫
      ((derivedTensorProductFunctor _).obj
        ((derivedPullback (fourierMukaiPr12 f g h)).obj L)).mapIso
          ((derivedPullback (fourierMukaiPr23 f g h)).mapIso e'))

end Congr

/-- The cohomology sheaves of a perfect complex on a scheme are quasi-coherent. -/
theorem isQCohAll_of_isPerfect {W : Scheme.{u}} {K : DerivedCategory W.Modules}
    (hK : IsPerfect (X := W.toRingedSpace) K) : IsQCohAll K :=
  PerfectApproximation.isQuasicoherent_homology_of_isPerfect W K hK

end AlgebraicGeometry
