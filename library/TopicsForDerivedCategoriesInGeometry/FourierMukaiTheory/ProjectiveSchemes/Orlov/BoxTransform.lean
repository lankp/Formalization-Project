/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.BoxTransform
public import Preliminaries.Categories.Functor.TensorComparison

/-!
# The transform of an external product, naturally in the transformed object

For `f : X ⟶ S` quasi-compact, quasi-separated and flat, `g : Y ⟶ S`, and objects `K`, `E` of
`D(𝒪_X)` and `B` of `D(𝒪_Y)` with quasi-coherent cohomology, there is an isomorphism
`L g^* R f_*(K ⊗ E) ⊗ B ≅ R pr_{2,*}(L pr_1^*K ⊗ (E ⊠ B))`. AxiomMath's
`AlgebraicGeometry.isIso_boxTransformMap` gives it for fixed `K`, naturally in `E` and in `B`. Here
the same composite is obtained from `CategoryTheory.Functor.tensorComparison`, which makes it
natural in `K` as well.

## Main definitions

* `AlgebraicGeometry.kernelIntegralTransformMap`: the functoriality of
  `N ↦ R pr_{2,*}(L pr_1^*K ⊗ N)` in `K`.
* `AlgebraicGeometry.boxTransformHom`: the comparison.

## Main results

* `AlgebraicGeometry.isIso_boxTransformHom`: the comparison is an isomorphism.
* `AlgebraicGeometry.boxTransformHom_naturality_transform`, `…_left`, `…_right`: naturality in `K`,
  `E` and `B`.

## References

* [Bal09, Lemma 7.11]
-/

@[expose] public section

open AlgebraicGeometry.Scheme.Modules (derivedPullback derivedPushforward)
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open DCAG.DerivedTensor.RingedSite
open DCAG.Cohomology.DerivedProjectionFormula (projectionFormulaMap
  projectionFormulaMap_natural_left projectionFormulaMap_natural_right)

universe u

attribute [local instance 100000] HasDerivedCategory.standard

noncomputable section

namespace AlgebraicGeometry

variable {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

/-- The natural transformation from `N ↦ R pr_{2,*}(L pr_1^*K ⊗ N)` to
`N ↦ R pr_{2,*}(L pr_1^*K' ⊗ N)` induced by a morphism `K ⟶ K'`. -/
def kernelIntegralTransformMap {K K' : DerivedCategory X.Modules} (a : K ⟶ K') :
    kernelIntegralTransform f g K ⟶ kernelIntegralTransform f g K' :=
  Functor.whiskerRight ((derivedTensorProductFunctor (pullback f g).toRingedSpace.sheaf).map
    ((fourierMukaiPullback f g).map a)) (fourierMukaiPushforward f g)

/-- The component at `E` of the transformation induced by `a : K ⟶ K'` is the value at `a` of the
transform with kernel `E`. -/
theorem kernelIntegralTransformMap_app_eq {K K' : DerivedCategory X.Modules} (a : K ⟶ K')
    (E : DerivedCategory (pullback f g).Modules) :
    (kernelIntegralTransformMap f g a).app E = (fourierMukai f g E).map a :=
  rfl

/-- The comparison `L g^* R f_*(K ⊗ E) ⊗ B ⟶ R pr_{2,*}(L pr_1^*K ⊗ (E ⊠ B))`: the composite of flat
base change, the projection formula along `pr_2`, the compatibility of `L pr_1^*` with the derived
tensor product and the associator. It is natural in `E`, in `B` and in `K`
(`AlgebraicGeometry.boxTransformHom_naturality_transform`). -/
def boxTransformHom (K E : DerivedCategory X.Modules) (B : DerivedCategory Y.Modules) :
    boxTransformTarget f g K E B ⟶ (kernelIntegralTransform f g K).obj (derivedBox f g E B) :=
  letI := Scheme.Modules.canonicalDerivedMonoidal (pullback f g)
  Functor.tensorComparison (C₁ := DerivedCategory X.Modules) (C₂ := DerivedCategory Y.Modules)
    (C₃ := DerivedCategory S.Modules) (D := DerivedCategory (pullback f g).Modules)
    (T₁ := derivedTensorProductFunctor X.toRingedSpace.sheaf)
    (T₂ := derivedTensorProductFunctor Y.toRingedSpace.sheaf)
    (T := derivedTensorProductFunctor (pullback f g).toRingedSpace.sheaf)
    (p' := derivedPullback (pullback.snd f g))
    (dbaseChange (pullback.fst f g) (pullback.snd f g) f g (pullback_condition_shHom f g))
    (projectionFormulaMap (pullback.snd f g).toLRSHom.toShHom)
    (DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso
      (pullback.fst f g).toLRSHom.toShHom).hom
    (fun A₁ A₂ A₃ : DerivedCategory (pullback f g).Modules ↦ (α_ A₁ A₂ A₃).hom) K E B

/-- **The comparison is natural in the transformed object** `K`. -/
theorem boxTransformHom_naturality_transform {K K' : DerivedCategory X.Modules} (a : K ⟶ K')
    (E : DerivedCategory X.Modules) (B : DerivedCategory Y.Modules) :
    ((derivedTensorProductFunctor Y.toRingedSpace.sheaf).map
      ((derivedPullback g).map ((derivedPushforward f).map
        (((derivedTensorProductFunctor X.toRingedSpace.sheaf).map a).app E)))).app B ≫
      boxTransformHom f g K' E B =
    boxTransformHom f g K E B ≫ (kernelIntegralTransformMap f g a).app (derivedBox f g E B) :=
  letI := Scheme.Modules.canonicalDerivedMonoidal (pullback f g)
  Functor.tensorComparison_naturality_left (D := DerivedCategory (pullback f g).Modules)
    (projectionFormulaMap_natural_left (pullback.snd f g).toLRSHom.toShHom)
    (fun x A₂ A₃ ↦ associator_naturality_left (C := DerivedCategory (pullback f g).Modules) x A₂ A₃)
    a E B

/-- **The comparison is natural in the first factor** `E`. -/
theorem boxTransformHom_naturality_left (K : DerivedCategory X.Modules)
    {E E' : DerivedCategory X.Modules} (a : E ⟶ E') (B : DerivedCategory Y.Modules) :
    ((derivedTensorProductFunctor Y.toRingedSpace.sheaf).map
      ((derivedPullback g).map ((derivedPushforward f).map
        (((derivedTensorProductFunctor X.toRingedSpace.sheaf).obj K).map a)))).app B ≫
      boxTransformHom f g K E' B =
    boxTransformHom f g K E B ≫
      (kernelIntegralTransform f g K).map (derivedBoxMapLeft f g a B) :=
  letI := Scheme.Modules.canonicalDerivedMonoidal (pullback f g)
  Functor.tensorComparison_naturality_middle (D := DerivedCategory (pullback f g).Modules)
    (projectionFormulaMap_natural_left (pullback.snd f g).toLRSHom.toShHom)
    (fun A₁ _ _ x A₃ ↦
      associator_naturality_middle (C := DerivedCategory (pullback f g).Modules) A₁ x A₃)
    K a B

/-- **The comparison is natural in the second factor** `B`. -/
theorem boxTransformHom_naturality_right (K E : DerivedCategory X.Modules)
    {B B' : DerivedCategory Y.Modules} (b : B ⟶ B') :
    ((derivedTensorProductFunctor Y.toRingedSpace.sheaf).obj
      ((derivedPullback g).obj ((derivedPushforward f).obj
        (((derivedTensorProductFunctor X.toRingedSpace.sheaf).obj K).obj E)))).map b ≫
      boxTransformHom f g K E B' =
    boxTransformHom f g K E B ≫
      (kernelIntegralTransform f g K).map (derivedBoxMapRight f g E b) :=
  letI := Scheme.Modules.canonicalDerivedMonoidal (pullback f g)
  Functor.tensorComparison_naturality_right (D := DerivedCategory (pullback f g).Modules)
    (projectionFormulaMap_natural_right (pullback.snd f g).toLRSHom.toShHom)
    (fun A₁ A₂ _ _ x ↦
      associator_naturality_right (C := DerivedCategory (pullback f g).Modules) A₁ A₂ x)
    K E b

/-- **The transform of an external product**: for `f` quasi-compact, quasi-separated and flat, the
comparison is an isomorphism at objects with quasi-coherent cohomology. AxiomMath's
`AlgebraicGeometry.isIso_boxTransformMap` is this statement for its own form of the composite. -/
theorem isIso_boxTransformHom [QuasiCompact f] [QuasiSeparated f] [Flat f]
    (K E : DerivedCategory X.Modules) (B : DerivedCategory Y.Modules) (hK : IsQCohAll K)
    (hE : IsQCohAll E) (hB : IsQCohAll B) : IsIso (boxTransformHom f g K E B) := by
  have hKE : IsQCohAll (((derivedTensorProductFunctor X.toRingedSpace.sheaf).obj K).obj E) :=
    isQCohAll_derivedTensor hK hE
  let _ := Scheme.Modules.canonicalDerivedMonoidal (pullback f g)
  exact Functor.isIso_tensorComparison (C₁ := DerivedCategory X.Modules)
    (C₂ := DerivedCategory Y.Modules) (C₃ := DerivedCategory S.Modules)
    (D := DerivedCategory (pullback f g).Modules) _ _ _ _ K E B
    (isIso_dbaseChange_app f g _ hKE)
    (isIso_projectionFormulaMap_snd f g _ B (isQCohAll_derivedPullback (pullback.fst f g) hKE) hB)
    ((DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso
      (pullback.fst f g).toLRSHom.toShHom).app (K, E)).isIso_hom (Iso.isIso_hom _)

end AlgebraicGeometry
