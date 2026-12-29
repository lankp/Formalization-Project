/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.DerivedRestrictTensorShift
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.BimoduleTensorComplex

/-!
# The tensor product over the right action on complexes, and shifts

For a K-flat complex `M` of `R`-modules, the tensor product `K ⊗ᴸ_R M` over the right action is
computed by the complex `bimoduleTensorComplex K M`.  The identification is an isomorphism of
functors of the complex `K` of `R ⊗[k] R`-modules, and it commutes with the shifts of `K`.

## Main definitions

* `DCAG.CompleteIntersection.bimoduleTensorComplexNatIso`: the isomorphism of functors.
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

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

set_option quotPrecheck false in
/-- The first inclusion `R → R ⊗[k] R`. -/
local notation "ι₁" =>
  (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R) (B := R)).toRingHom

set_option quotPrecheck false in
/-- The second inclusion `R → R ⊗[k] R`. -/
local notation "ι₂" =>
  (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := R)).toRingHom

variable (k) in
/-- For a complex `M` of `R`-modules, the canonical morphism from the tensor product `K ⊗ᴸ_R M` over
the right action to the complex `bimoduleTensorComplex K M`, natural in the complex `K`. -/
def bimoduleTensorToComplex (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    DerivedCategory.Q ⋙ (bimoduleTensor k R).flip.obj (DerivedCategory.Q.obj M) ⟶
      restrictTensorFunctor ι₁ ι₂ M ⋙ DerivedCategory.Q :=
  derivedRestrictTensorToComplex ι₁ ι₂ M

instance (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    NatTrans.CommShift (bimoduleTensorToComplex k M) ℤ :=
  inferInstanceAs (NatTrans.CommShift (derivedRestrictTensorToComplex ι₁ ι₂ M) ℤ)

/-- The diagram chase in the proof of `bimoduleTensorToComplex_app`. -/
private lemma bimoduleTensorToComplex_app_diagram {𝒟 : Type*} [Category* 𝒟] {X Y Z : 𝒟} (x : X ⟶ Y)
    (x' : X ⟶ Y) (y : Y ⟶ Z) (h : x = x') : (𝟙 _ ≫ 𝟙 _ ≫ x) ≫ 𝟙 _ ≫ y ≫ 𝟙 _ = x' ≫ y := by
  subst h
  simp only [Category.id_comp, Category.comp_id]

/-- For `M` K-flat, the natural morphism from `K ⊗ᴸ_R M` to the complex `bimoduleTensorComplex K M`
is the isomorphism `bimoduleTensorComplexIso`. -/
lemma bimoduleTensorToComplex_app (K : CochainComplex (ModuleCat.{u} (R ⊗[k] R)) ℤ)
    {M : CochainComplex (ModuleCat.{u} R) ℤ} (hM : M.KFlat) :
    (bimoduleTensorToComplex k M).app K = (bimoduleTensorComplexIso K hM).hom := by
  let D := (ModuleCat.restrictScalars.{u, u, u} ι₁).mapDerivedCategory
  have h := derivedTensorToTotalComplex_app K (kFlat_baseChange ι₂ M hM)
  exact bimoduleTensorToComplex_app_diagram _ _ _ (congrArg D.map (congrArg (_ ≫ ·) h))

variable (k) in
/-- For a K-flat complex `M` of `R`-modules, `K ⊗ᴸ_R M` is computed by the complex
`bimoduleTensorComplex K M`, as an isomorphism of functors of the complex `K`. -/
def bimoduleTensorComplexNatIso {M : CochainComplex (ModuleCat.{u} R) ℤ} (hM : M.KFlat) :
    DerivedCategory.Q ⋙ (bimoduleTensor k R).flip.obj (DerivedCategory.Q.obj M) ≅
      restrictTensorFunctor ι₁ ι₂ M ⋙ DerivedCategory.Q :=
  haveI : ∀ K, IsIso ((bimoduleTensorToComplex k M).app K) := fun K ↦ by
    rw [bimoduleTensorToComplex_app K hM]
    exact Iso.isIso_hom (bimoduleTensorComplexIso K hM)
  haveI := NatIso.isIso_of_isIso_app (bimoduleTensorToComplex k M)
  asIso (bimoduleTensorToComplex k M)

/-- For `M` K-flat, the isomorphism of functors `bimoduleTensorComplexNatIso` at a complex `K` is
the isomorphism from `K ⊗ᴸ_R M` to the complex `bimoduleTensorComplex K M`. -/
lemma bimoduleTensorComplexNatIso_hom_app {M : CochainComplex (ModuleCat.{u} R) ℤ}
    (hM : M.KFlat) (K : CochainComplex (ModuleCat.{u} (R ⊗[k] R)) ℤ) :
    (bimoduleTensorComplexNatIso k hM).hom.app K = (bimoduleTensorComplexIso K hM).hom :=
  bimoduleTensorToComplex_app K hM

/-- The identification of `K ⊗ᴸ_R M` with a complex commutes with the shifts of `K`. -/
instance instCommShiftBimoduleTensorComplexNatIsoHom {M : CochainComplex (ModuleCat.{u} R) ℤ}
    (hM : M.KFlat) : NatTrans.CommShift (bimoduleTensorComplexNatIso k hM).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift (bimoduleTensorToComplex k M) ℤ)

end DCAG.CompleteIntersection
