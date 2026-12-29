/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.DerivedRestrictTensor
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.BimoduleTensorShift

/-!
# The tensor product of a bimodule with a module over the right action

Let `R` be a commutative `k`-algebra.  For an `R`-bimodule `P` over `k`, that is a module over
`R ⊗[k] R`, and an `R`-module `M`, the tensor product `P ⊗_R M` over the right action of `R` on `P`
is an `R`-module through the left action.  This file proves that the functor `(P, M) ↦ P ⊗ᴸ_R M` on
derived categories, defined by `P ⊗ᴸ_{R ⊗[k] R} Lι₂^* M`, is the derived functor of this tensor
product: there is a morphism from `K ⊗ᴸ_R M` to the total complex of `Kᵖ ⊗_R M^q`, natural in the
complexes `K` and `M`, and it is an isomorphism when `M` is K-flat.

## Main definitions

* `DCAG.CompleteIntersection.rightTensor`: the bifunctor `(P, M) ↦ P ⊗_R M`.
* `DCAG.CompleteIntersection.bimoduleTensorToRightTensor`: the natural morphism from
  `K ⊗ᴸ_R M` to the total complex of `Kᵖ ⊗_R M^q`.
* `DCAG.CompleteIntersection.bimoduleTensorIsoRightTensor`: the isomorphism for `M` K-flat.

## Main results

* `DCAG.CompleteIntersection.isIso_bimoduleTensorToRightTensor_app_app`: for `M` K-flat the
  natural morphism is an isomorphism.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Notation 4.1.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
  CochainComplex.ExtendScalars CochainComplex.KFlatBifunctor

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]

set_option quotPrecheck false in
/-- The first inclusion `R → R ⊗[k] R`. -/
local notation "ι₁" =>
  (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R) (B := R)).toRingHom

set_option quotPrecheck false in
/-- The second inclusion `R → R ⊗[k] R`. -/
local notation "ι₂" =>
  (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := R)).toRingHom

/-- The tensor product `P ⊗_R M` of an `R`-bimodule `P` over `k` with an `R`-module `M` over the
right action of `R` on `P`, as an `R`-module through the left action:
`r • (p ⊗ m) = ((r ⊗ 1) • p) ⊗ m` and `((1 ⊗ r) • p) ⊗ m = p ⊗ (r • m)`.  An abbreviation, so that
the additivity of `ModuleCat.tensorOver` in each variable applies. -/
abbrev rightTensor : ModuleCat.{u} (R ⊗[k] R) ⥤ ModuleCat.{u} R ⥤ ModuleCat.{u} R :=
  ModuleCat.tensorOver ι₁ ι₂

/-- The morphism from `K ⊗ᴸ_R M` to the complex of `R`-modules underlying `K ⊗ (R ⊗[k] M)`, natural
in the complexes `K` and `M`. -/
def bimoduleTensorToRestrictTensor :
    DerivedCategory.Q ⋙ bimoduleTensor k R ⋙
        (Functor.whiskeringLeft _ _ _).obj DerivedCategory.Q ⟶
      restrictTensorBifunctor ι₁ ι₂ ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q :=
  derivedRestrictTensorComparison ι₁ ι₂

/-- The transformation `bimoduleTensorToRestrictTensor k R` at complexes `K` and `M` is the morphism
`bimoduleTensorToComplex` from `K ⊗ᴸ_R M` to the complex `bimoduleTensorComplex K M`. -/
lemma bimoduleTensorToRestrictTensor_app_app (K : CochainComplex (ModuleCat.{u} (R ⊗[k] R)) ℤ)
    (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    ((bimoduleTensorToRestrictTensor k R).app K).app M = (bimoduleTensorToComplex k M).app K :=
  (derivedRestrictTensorToComplex_app ι₁ ι₂ K M).symm

/-- The morphism from the derived tensor product `K ⊗ᴸ_R M` to the total complex of the tensor
products `Kᵖ ⊗_R M^q` over the right action, natural in the complex `K` of bimodules and the complex
`M` of modules. -/
def bimoduleTensorToRightTensor :
    DerivedCategory.Q ⋙ bimoduleTensor k R ⋙
        (Functor.whiskeringLeft _ _ _).obj DerivedCategory.Q ⟶
      totalBifunctor (rightTensor k R) ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q :=
  bimoduleTensorToRestrictTensor k R ≫
    Functor.whiskerRight (tensorOverIsoRestrictTensor ι₁ ι₂).inv _

/-- The natural morphism from `K ⊗ᴸ_R M` to the total complex of `Kᵖ ⊗_R M^q` is the morphism to the
complex `bimoduleTensorComplex K M`, followed by the identification of the two complexes. -/
lemma bimoduleTensorToRightTensor_app_app (K : CochainComplex (ModuleCat.{u} (R ⊗[k] R)) ℤ)
    (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    ((bimoduleTensorToRightTensor k R).app K).app M =
      (bimoduleTensorToComplex k M).app K ≫
        DerivedCategory.Q.map (tensorOverTotalIso ι₁ ι₂ K M).inv :=
  congrArg (· ≫ _) (bimoduleTensorToRestrictTensor_app_app k R K M)

/-- **Notation 4.1** (`not:local_action`), the tensor product over the right action.  For a K-flat
complex `M` of `R`-modules and a complex `K` of `R ⊗[k] R`-modules, the natural morphism from
`K ⊗ᴸ_R M` to the total complex of the tensor products `Kᵖ ⊗_R M^q` over the right action of `R` on
`Kᵖ`, a complex of `R`-modules through the left action, is an isomorphism.

Source statement: "For every $M\in D(R)$, tensoring over the right $R$-action
$(-)\otimes^{\mathbf{L}}_R M$ gives $\xi\otimes_R^{\mathbf{L}}M\colon M\to M[2]$ in $D(R)$.  Here
the left $R$-action is fixed, and we use the natural identification $R\otimes_R^{\mathbf{L}}M\cong
M$."

The functor `bimoduleTensor` is defined by the formula
$P\otimes^{\mathbf L}_{R\otimes_kR}\mathbf L\iota_2^*M$; this theorem says that it is the derived
functor of the tensor product over the right action, for every commutative ring `k`. -/
@[paper Lan26l "not:local_action" "(right action)"]
theorem isIso_bimoduleTensorToRightTensor_app_app
    (K : CochainComplex (ModuleCat.{u} (R ⊗[k] R)) ℤ) {M : CochainComplex (ModuleCat.{u} R) ℤ}
    (hM : M.KFlat) : IsIso (((bimoduleTensorToRightTensor k R).app K).app M) := by
  rw [bimoduleTensorToRightTensor_app_app, bimoduleTensorToComplex_app K hM]
  exact Iso.isIso_hom (bimoduleTensorComplexIso K hM ≪≫
    DerivedCategory.Q.mapIso (tensorOverTotalIso ι₁ ι₂ K M).symm)

/-- For `M` K-flat, the isomorphism between `K ⊗ᴸ_R M` and the total complex of the tensor products
`Kᵖ ⊗_R M^q` over the right action. -/
def bimoduleTensorIsoRightTensor (K : CochainComplex (ModuleCat.{u} (R ⊗[k] R)) ℤ)
    {M : CochainComplex (ModuleCat.{u} R) ℤ} (hM : M.KFlat) :
    ((bimoduleTensor k R).obj (DerivedCategory.Q.obj K)).obj (DerivedCategory.Q.obj M) ≅
      DerivedCategory.Q.obj (totalComplex (rightTensor k R) K M) :=
  haveI := isIso_bimoduleTensorToRightTensor_app_app k R K hM
  asIso (((bimoduleTensorToRightTensor k R).app K).app M)

end DCAG.CompleteIntersection
