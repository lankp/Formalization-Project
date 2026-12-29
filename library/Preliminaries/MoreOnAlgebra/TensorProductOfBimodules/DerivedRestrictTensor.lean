/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedTensorProduct.DerivedExtensionScalars
public import Preliminaries.MoreOnAlgebra.DerivedTensorProduct.DerivedTensorTotalComplex
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.TensorOver

/-!
# The derived tensor product along a homomorphism, with restricted scalars

Let `a : A → C` and `j : R → C` be homomorphisms of commutative rings.  This file defines the
functor `(Y, M) ↦ Y ⊗ᴸ_C (C ⊗ᴸ_R M)` from `D(C) × D(R)` to `D(A)`, the scalars being restricted
along `a`, and its canonical morphism to the complex `Y ⊗_R M` for complexes `Y` and `M`.  The
morphism is an isomorphism when `M` is K-flat.

## Main definitions

* `CochainComplex.ExtendScalars.derivedRestrictTensor`: the functor `D(C) ⥤ D(R) ⥤ D(A)`.
* `CochainComplex.ExtendScalars.derivedRestrictTensorComparison`: the canonical morphism.

## Main results

* `CochainComplex.ExtendScalars.isIso_derivedRestrictTensorComparison_app_app`: it is an isomorphism
  for `M` K-flat.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe u

noncomputable section

namespace CochainComplex.ExtendScalars

open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
  CochainComplex.KFlatBifunctor

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {A C R : Type u} [CommRing A] [CommRing C] [CommRing R] (a : A →+* C) (j : R →+* C)

/-- The functor `(Y, M) ↦ Y ⊗ᴸ_C (C ⊗ᴸ_R M)`, with scalars restricted along `a : A → C`. -/
def derivedRestrictTensor :
    DerivedCategory (ModuleCat.{u} C) ⥤ DerivedCategory (ModuleCat.{u} R) ⥤
      DerivedCategory (ModuleCat.{u} A) :=
  (canonicalDerivedTensorProductFunctor C ⋙ (Functor.whiskeringLeft _ _ _).obj
    (totalDerivedExtensionScalars.{u, u, u} j).functor) ⋙ (Functor.whiskeringRight _ _ _).obj
      (ModuleCat.restrictScalars.{u, u, u} a).mapDerivedCategory

/-- The diagram chase in the proof of the naturality of `derivedRestrictTensorComparison`. -/
private lemma derivedRestrictTensorComparison_diagram {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟]
    {D : 𝒞 ⥤ 𝒟} {A A' B B' C C' : 𝒞} {E E' : 𝒟} (m : A ⟶ A') (e : A ⟶ B) (e' : A' ⟶ B')
    (m' : B ⟶ B') (t : B ⟶ C) (t' : B' ⟶ C') (n : C ⟶ C') (f : D.obj C ⟶ E) (f' : D.obj C' ⟶ E')
    (r : E ⟶ E') (w₁ : m ≫ e' = e ≫ m') (w₂ : m' ≫ t' = t ≫ n) (w₃ : D.map n ≫ f' = f ≫ r) :
    D.map m ≫ D.map (e' ≫ t') ≫ f' = (D.map (e ≫ t) ≫ f) ≫ r := by
  rw [← Functor.map_comp_assoc, reassoc_of% w₁, w₂, ← Category.assoc e t n, Functor.map_comp,
    Category.assoc, w₃, Category.assoc]

/-- The canonical morphism from `Y ⊗ᴸ_C (C ⊗ᴸ_R M)` to the complex `Y ⊗_R M`, over `A`. -/
def derivedRestrictTensorComparisonApp (Y : CochainComplex (ModuleCat.{u} C) ℤ)
    (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    ((derivedRestrictTensor a j).obj (DerivedCategory.Q.obj Y)).obj (DerivedCategory.Q.obj M) ⟶
      DerivedCategory.Q.obj (restrictTensor a j Y M) :=
  (ModuleCat.restrictScalars.{u, u, u} a).mapDerivedCategory.map
      (((canonicalDerivedTensorProductFunctor C).obj (DerivedCategory.Q.obj Y)).map
          ((extendScalarsComparison j).app M) ≫
        ((derivedTensorToTotalBifunctor C).app Y).app ((mapCochainComplex j).obj M)) ≫
    (ModuleCat.restrictScalars.{u, u, u} a).mapDerivedCategoryFactors.hom.app _

/-- The canonical morphism from `Y ⊗ᴸ_C (C ⊗ᴸ_R M)` to the complex `Y ⊗_R M` is natural in the
complex `M`. -/
lemma derivedRestrictTensorComparisonApp_naturality_right
    (Y : CochainComplex (ModuleCat.{u} C) ℤ) {M M' : CochainComplex (ModuleCat.{u} R) ℤ}
    (m : M ⟶ M') :
    ((derivedRestrictTensor a j).obj (DerivedCategory.Q.obj Y)).map (DerivedCategory.Q.map m) ≫
        derivedRestrictTensorComparisonApp a j Y M' =
      derivedRestrictTensorComparisonApp a j Y M ≫
        DerivedCategory.Q.map (((restrictTensorBifunctor a j).obj Y).map m) := by
  let T := (canonicalDerivedTensorProductFunctor C).obj (DerivedCategory.Q.obj Y)
  have h₁ := (T.map_comp _ _).symm.trans ((congrArg T.map
    ((extendScalarsComparison j).naturality m)).trans (T.map_comp _ _))
  exact derivedRestrictTensorComparison_diagram _ _ _ _ _ _ _ _ _ _ h₁
    (((derivedTensorToTotalBifunctor C).app Y).naturality ((mapCochainComplex j).map m))
    ((ModuleCat.restrictScalars.{u, u, u} a).mapDerivedCategoryFactors.hom.naturality _)

/-- The canonical morphism from `Y ⊗ᴸ_C (C ⊗ᴸ_R M)` to the complex `Y ⊗_R M` is natural in the
complex `Y`. -/
lemma derivedRestrictTensorComparisonApp_naturality_left
    {Y Y' : CochainComplex (ModuleCat.{u} C) ℤ} (g : Y ⟶ Y')
    (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    ((derivedRestrictTensor a j).map (DerivedCategory.Q.map g)).app (DerivedCategory.Q.obj M) ≫
        derivedRestrictTensorComparisonApp a j Y' M =
      derivedRestrictTensorComparisonApp a j Y M ≫
        DerivedCategory.Q.map (((restrictTensorBifunctor a j).map g).app M) := by
  let T := canonicalDerivedTensorProductFunctor C
  exact derivedRestrictTensorComparison_diagram _ _ _ _ _ _ _ _ _ _
    ((T.map (DerivedCategory.Q.map g)).naturality ((extendScalarsComparison j).app M)).symm
    (NatTrans.congr_app ((derivedTensorToTotalBifunctor C).naturality g)
      ((mapCochainComplex j).obj M))
    ((ModuleCat.restrictScalars.{u, u, u} a).mapDerivedCategoryFactors.hom.naturality _)

/-- The canonical morphism from `Y ⊗ᴸ_C (C ⊗ᴸ_R M)` to the complex `Y ⊗_R M`, over `A`, natural in
the complexes `Y` and `M`. -/
def derivedRestrictTensorComparison :
    DerivedCategory.Q ⋙ derivedRestrictTensor a j ⋙
        (Functor.whiskeringLeft _ _ _).obj DerivedCategory.Q ⟶
      restrictTensorBifunctor a j ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q where
  app Y :=
    { app M := derivedRestrictTensorComparisonApp a j Y M
      naturality _ _ m := derivedRestrictTensorComparisonApp_naturality_right a j Y m }
  naturality _ _ g :=
    NatTrans.ext (funext fun M ↦ derivedRestrictTensorComparisonApp_naturality_left a j g M)

/-- The component at `(Y, M)` of the canonical morphism of bifunctors is the canonical morphism from
`Y ⊗ᴸ_C (C ⊗ᴸ_R M)` to the complex `Y ⊗_R M`. -/
lemma derivedRestrictTensorComparison_app_app (Y : CochainComplex (ModuleCat.{u} C) ℤ)
    (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    ((derivedRestrictTensorComparison a j).app Y).app M =
      derivedRestrictTensorComparisonApp a j Y M :=
  rfl

/-- The canonical morphism from `Y ⊗ᴸ_C (C ⊗ᴸ_R M)` to the complex `Y ⊗_R M` is an isomorphism when
`M` is K-flat (AxiomMath's `kFlat_baseChange` and `comparisonRight`). -/
lemma isIso_derivedRestrictTensorComparison_app_app (Y : CochainComplex (ModuleCat.{u} C) ℤ)
    {M : CochainComplex (ModuleCat.{u} R) ℤ} (hM : M.KFlat) :
    IsIso (((derivedRestrictTensorComparison a j).app Y).app M) := by
  have h₁ := isIso_extendScalarsComparison_app j M hM
  have h₂ : IsIso (((derivedTensorToTotalBifunctor C).app Y).app ((mapCochainComplex j).obj M)) :=
    (congrArg (IsIso ·) (derivedTensorToTotalComplex_app Y (kFlat_baseChange j M hM))).mpr
      (Iso.isIso_hom _)
  let T := (canonicalDerivedTensorProductFunctor C).obj (DerivedCategory.Q.obj Y)
  let e := (ModuleCat.restrictScalars.{u, u, u} a).mapDerivedCategory.mapIso
    (T.mapIso (asIso ((extendScalarsComparison j).app M)) ≪≫
      asIso (((derivedTensorToTotalBifunctor C).app Y).app ((mapCochainComplex j).obj M))) ≪≫
      (ModuleCat.restrictScalars.{u, u, u} a).mapDerivedCategoryFactors.app _
  exact e.isIso_hom

end CochainComplex.ExtendScalars
