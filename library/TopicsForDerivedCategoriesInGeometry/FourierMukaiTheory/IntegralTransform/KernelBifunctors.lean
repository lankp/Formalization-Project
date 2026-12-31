/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.DiagonalKernelIdentity
public import Mathlib.CategoryTheory.Functor.Trifunctor
public import Preliminaries.Categories.Functor.NatIsoMultivariable
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.CompositionNaturality
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.KernelBifunctors.Defs

/-!
# Integral transforms and convolutions as functors of several variables

For quasi-compact and quasi-separated schemes $X$, $Y$, $Z$ and $W$ over $S$, the integral transform
$\Phi_K(M)$ is a functor of $M$ and $K$, and the convolution of kernels is a functor of both
kernels, on the complexes with quasi-coherent cohomology.  The associativity of the convolution, its
units and the composition of integral transforms are isomorphisms of functors in all variables.

## Main definitions

* `AlgebraicGeometry.convolutionAssocNatIso`: the associativity, as an isomorphism of functors of
  three kernels.
* `AlgebraicGeometry.diagonalConvolutionNatIso`, `AlgebraicGeometry.convolutionDiagonalNatIso`:
  the units, as isomorphisms of functors of the kernel.
* `AlgebraicGeometry.fourierMukaiDiagonalNatIso`: the integral transform with kernel
  $\mathcal{O}_\Delta$ is the identity functor.
* `AlgebraicGeometry.fourierMukaiCompNatIso`: the composition of integral transforms, as an
  isomorphism of functors of the complex and two kernels.

## Main results

The lemmas `…_hom_app…` say that the components are AxiomMath's isomorphisms.

## References

* [Stacks Project, Tag 0FYS](https://stacks.math.columbia.edu/tag/0FYS)
* [Stacks Project, Tag 0G0F](https://stacks.math.columbia.edu/tag/0G0F)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

variable {S X Y Z W : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (h : Z ⟶ S) (k : W ⟶ S)
  [QuasiCompact f] [QuasiSeparated f] [QuasiCompact g] [QuasiSeparated g]
  [QuasiCompact h] [QuasiSeparated h] [QuasiCompact k] [QuasiSeparated k]

/-- **The associativity of the convolution, as an isomorphism of functors of three kernels.**  Its
components are AxiomMath's `fourierMukaiConvolutionAssocIso`. -/
def convolutionAssocNatIso [Flat f] [Flat k] :
    bifunctorComp₁₂ (convolutionBifunctor f g h) (convolutionBifunctor f h k) ≅
      bifunctorComp₂₃ (convolutionBifunctor f g k) (convolutionBifunctor g h k) :=
  NatIso.ofComponents₃
    (fun K K' K'' ↦ ObjectProperty.isoMk _
      (fourierMukaiConvolutionAssocIso K.property K'.property K''.property))
    (fun u K' K'' ↦ ObjectProperty.hom_ext _ <|
      (fourierMukaiConvolutionAssocIso_commSq u.hom (𝟙 K'.obj) (𝟙 K''.obj) _ _ _ _ _ _).w.trans
        (congrArg (fun t ↦ _ ≫ fourierMukaiConvolutionMap f g k u.hom t)
          (fourierMukaiConvolutionMap_id g h k K'.obj K''.obj)))
    (fun K _ _ u K'' ↦ ObjectProperty.hom_ext _
      (fourierMukaiConvolutionAssocIso_commSq (𝟙 K.obj) u.hom (𝟙 K''.obj) _ _ _ _ _ _).w)
    (fun K K' _ _ u ↦ ObjectProperty.hom_ext _ <|
      (congrArg (fun t ↦ fourierMukaiConvolutionMap f h k t u.hom ≫ _)
        (fourierMukaiConvolutionMap_id f g h K.obj K'.obj).symm).trans
          (fourierMukaiConvolutionAssocIso_commSq (𝟙 K.obj) (𝟙 K'.obj) u.hom _ _ _ _ _ _).w)

/-- **The diagonal is a left unit of the convolution, as an isomorphism of functors of the
kernel.**  Its components are AxiomMath's `diagonalKernelConvolutionIso`. -/
def diagonalConvolutionNatIso [IsSeparated f] [Flat h] :
    (convolutionBifunctor f f h).obj
      ⟨diagonalKernel f, isQuasicoherent_homology_diagonalKernel f⟩ ≅ 𝟭 _ :=
  NatIso.ofComponents (fun K ↦ ObjectProperty.isoMk _ (diagonalKernelConvolutionIso f h K.obj))
    fun u ↦ ObjectProperty.hom_ext _ (diagonalKernelConvolutionIso_commSq f h u.hom).w

/-- **The diagonal is a right unit of the convolution, as an isomorphism of functors of the
kernel.**  Its components are AxiomMath's `convolutionDiagonalKernelIso`. -/
def convolutionDiagonalNatIso [IsSeparated g] [Flat f] :
    (convolutionBifunctor f g g).flip.obj
      ⟨diagonalKernel g, isQuasicoherent_homology_diagonalKernel g⟩ ≅ 𝟭 _ :=
  NatIso.ofComponents (fun K ↦ ObjectProperty.isoMk _ (convolutionDiagonalKernelIso f g K.obj))
    fun u ↦ ObjectProperty.hom_ext _ (convolutionDiagonalKernelIso_commSq f g u.hom).w

/-- **The integral transform with kernel $\mathcal{O}_\Delta$ is the identity, as an isomorphism of
functors of the complex.**  Its components are those of AxiomMath's
`fourierMukaiDiagonalKernelIso`. -/
def fourierMukaiDiagonalNatIso [IsSeparated f] :
    (fourierMukaiBifunctor f f).flip.obj
      ⟨diagonalKernel f, isQuasicoherent_homology_diagonalKernel f⟩ ≅ 𝟭 _ :=
  NatIso.ofComponents (fun M ↦ ObjectProperty.isoMk _ ((fourierMukaiDiagonalKernelIso f).app M.obj))
    fun m ↦ ObjectProperty.hom_ext _ <|
      (congrArg (· ≫ _) (fourierMukaiMap_id_right f f m.hom (diagonalKernel f))).trans
        ((fourierMukaiDiagonalKernelIso f).hom.naturality m.hom)

/-- **The composition of integral transforms, as an isomorphism of functors of the complex and the
two kernels.**  Its components are those of AxiomMath's `quasiCoherentFourierMukaiCompNatIso`. -/
def fourierMukaiCompNatIso [Flat g] (htor : TorIndependent f h) :
    bifunctorComp₁₂ (fourierMukaiBifunctor f g) (fourierMukaiBifunctor g h) ≅
      bifunctorComp₂₃ (fourierMukaiBifunctor f h) (convolutionBifunctor f g h) :=
  NatIso.ofComponents₃
    (fun M K K' ↦ (quasiCoherentFourierMukaiCompNatIso f g h htor K.property K'.property).app M)
    (fun m K K' ↦ ObjectProperty.hom_ext _ <|
      (quasiCoherentFourierMukaiCompNatIso_commSq f g h (𝟙 K.obj) (𝟙 K'.obj) m htor
        K.property K.property K'.property K'.property).w.trans
          (congrArg (fun t ↦ _ ≫ fourierMukaiMap f h m.hom t)
            (fourierMukaiConvolutionMap_id f g h K.obj K'.obj)))
    (fun M {K L} u K' ↦ ObjectProperty.hom_ext _
      (quasiCoherentFourierMukaiCompNatIso_commSq f g h u.hom (𝟙 K'.obj) (𝟙 M) htor
        K.property L.property K'.property K'.property).w)
    (fun M K {K' L'} u ↦ ObjectProperty.hom_ext _ <|
      (congrArg (fun t ↦ fourierMukaiMap g h t u.hom ≫ _)
        (fourierMukaiMap_id f g M.obj K.obj).symm).trans
          (quasiCoherentFourierMukaiCompNatIso_commSq f g h (𝟙 K.obj) u.hom (𝟙 M) htor
            K.property K.property K'.property L'.property).w)

/-! ### The components -/

/-- The components of `convolutionAssocNatIso` are AxiomMath's `fourierMukaiConvolutionAssocIso`. -/
@[simp]
theorem convolutionAssocNatIso_hom_app_app_app_hom [Flat f] [Flat k]
    (K : QuasicoherentDerivedCategory (pullback f g))
    (K' : QuasicoherentDerivedCategory (pullback g h))
    (K'' : QuasicoherentDerivedCategory (pullback h k)) :
    ((((convolutionAssocNatIso f g h k).hom.app K).app K').app K'').hom =
      (fourierMukaiConvolutionAssocIso K.property K'.property K''.property).hom := rfl

/-- The components of `diagonalConvolutionNatIso` are AxiomMath's `diagonalKernelConvolutionIso`. -/
@[simp]
theorem diagonalConvolutionNatIso_hom_app_hom [IsSeparated f] [Flat h]
    (K : QuasicoherentDerivedCategory (pullback f h)) :
    ((diagonalConvolutionNatIso f h).hom.app K).hom =
      (diagonalKernelConvolutionIso f h K.obj).hom := rfl

/-- The components of `convolutionDiagonalNatIso` are AxiomMath's `convolutionDiagonalKernelIso`. -/
@[simp]
theorem convolutionDiagonalNatIso_hom_app_hom [IsSeparated g] [Flat f]
    (K : QuasicoherentDerivedCategory (pullback f g)) :
    ((convolutionDiagonalNatIso f g).hom.app K).hom =
      (convolutionDiagonalKernelIso f g K.obj).hom := rfl

/-- The components of `fourierMukaiDiagonalNatIso` are those of AxiomMath's
`fourierMukaiDiagonalKernelIso`. -/
@[simp]
theorem fourierMukaiDiagonalNatIso_hom_app_hom [IsSeparated f]
    (M : QuasicoherentDerivedCategory X) :
    ((fourierMukaiDiagonalNatIso f).hom.app M).hom =
      (fourierMukaiDiagonalKernelIso f).hom.app M.obj := rfl

/-- The components of `fourierMukaiCompNatIso` are those of AxiomMath's
`quasiCoherentFourierMukaiCompNatIso`. -/
@[simp]
theorem fourierMukaiCompNatIso_hom_app_app_app [Flat g] (htor : TorIndependent f h)
    (M : QuasicoherentDerivedCategory X) (K : QuasicoherentDerivedCategory (pullback f g))
    (K' : QuasicoherentDerivedCategory (pullback g h)) :
    (((fourierMukaiCompNatIso f g h htor).hom.app M).app K).app K' =
      (quasiCoherentFourierMukaiCompNatIso f g h htor K.property K'.property).hom.app M := rfl

end AlgebraicGeometry
