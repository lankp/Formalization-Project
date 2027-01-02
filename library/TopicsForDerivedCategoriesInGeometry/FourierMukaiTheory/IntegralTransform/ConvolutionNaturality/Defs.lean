/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.DerivedTensorMap.Defs

/-!
# The convolution of kernels is natural in the kernels

## Main definitions

* `AlgebraicGeometry.fourierMukaiConvolutionMap`: the morphism of convolutions.
* `AlgebraicGeometry.fourierMukaiConvolutionTensorMap`: the map of the tensor products which
  define the convolutions.
-/

@[expose] public section

open AlgebraicGeometry.Scheme.Modules (derivedPullback derivedPushforward)
open CategoryTheory CategoryTheory.Limits
open DCAG.DerivedTensor.RingedSite

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

variable {S X Y Z W : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (h : Z ⟶ S) (k : W ⟶ S)

section Map

variable {K L M : DerivedCategory (pullback f g).Modules}
  {K' L' M' : DerivedCategory (pullback g h).Modules}

/-- The morphism $\mathbf Lp_{12}^*u \otimes^{\mathbf L} \mathbf Lp_{23}^*u'$ of complexes on
$X \times_S Y \times_S Z$. -/
noncomputable def fourierMukaiConvolutionTensorMap (u : K ⟶ L) (u' : K' ⟶ L') :
    fourierMukaiConvolutionTensor f g h K K' ⟶ fourierMukaiConvolutionTensor f g h L L' :=
  dtenMap ((derivedPullback (fourierMukaiPr12 f g h)).map u)
    ((derivedPullback (fourierMukaiPr23 f g h)).map u')

/-- The morphism of convolutions $\mathbf R(p_{13})_*(\mathbf Lp_{12}^*u \otimes^{\mathbf L}
\mathbf Lp_{23}^*u')$ which morphisms $u$ and $u'$ of kernels induce. -/
noncomputable def fourierMukaiConvolutionMap (u : K ⟶ L) (u' : K' ⟶ L') :
    fourierMukaiConvolution f g h K K' ⟶ fourierMukaiConvolution f g h L L' :=
  (derivedPushforward (fourierMukaiPr13 f g h)).map (fourierMukaiConvolutionTensorMap f g h u u')

end Map

end AlgebraicGeometry
