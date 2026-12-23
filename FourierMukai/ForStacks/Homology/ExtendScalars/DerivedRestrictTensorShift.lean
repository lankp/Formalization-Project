/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.Homology.ExtendScalars.DerivedRestrictTensor

/-!
# The derived tensor product along a homomorphism, and shifts

The functor `(Y, M) ↦ Y ⊗ᴸ_C (C ⊗ᴸ_R M)` of
`FourierMukai.ForStacks.Homology.ExtendScalars.DerivedRestrictTensor` commutes with the shifts in
both variables, and its canonical morphism to the complex `Y ⊗_R M` commutes with the shifts of `Y`.

## Main definitions

* `CochainComplex.ExtendScalars.derivedRestrictTensorToComplex`: for a complex `M`, the canonical
  morphism as a natural transformation of functors of `Y`.

## Main results

* `CochainComplex.ExtendScalars.instCommShift₂IntDerivedRestrictTensor`: the functor commutes with
  the shifts in both variables.
* `CochainComplex.ExtendScalars.instCommShiftDerivedRestrictTensorToComplex`: the canonical morphism
  commutes with the shifts.
-/

open CategoryTheory MonoidalCategory

universe u

noncomputable section

namespace CochainComplex.ExtendScalars

open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
  CochainComplex.KFlatBifunctor

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {A C R : Type u} [CommRing A] [CommRing C] [CommRing R] (a : A →+* C) (j : R →+* C)

/-- The functor `(Y, M) ↦ Y ⊗ᴸ_C (C ⊗ᴸ_R M)` commutes with the shifts in both variables, with the
sign `(-1) ^ (p * q)`. -/
instance instCommShift₂IntDerivedRestrictTensor : (derivedRestrictTensor a j).CommShift₂Int :=
  inferInstanceAs (((canonicalDerivedTensorProductFunctor C ⋙ (Functor.whiskeringLeft _ _ _).obj
    (totalDerivedExtensionScalars.{u, u, u} j).functor) ⋙ (Functor.whiskeringRight _ _ _).obj
      (ModuleCat.restrictScalars.{u, u, u} a).mapDerivedCategory).CommShift₂Int)

/-- The functor `K ↦ K ⊗ᴸ_R M` is the derived tensor product with the extension of scalars of `M`
along `j`, then restriction along `a`. -/
def derivedRestrictTensorFlipObjIso (M : DerivedCategory (ModuleCat.{u} R)) :
    (derivedRestrictTensor a j).flip.obj M ≅
      (canonicalDerivedTensorProductFunctor C).flip.obj
          ((totalDerivedExtensionScalars.{u, u, u} j).functor.obj M) ⋙
        (ModuleCat.restrictScalars.{u, u, u} a).mapDerivedCategory :=
  Iso.refl _

/-- The isomorphism `derivedRestrictTensorFlipObjIso` commutes with the shifts. -/
instance instCommShiftDerivedRestrictTensorFlipObjIsoHom (M : DerivedCategory (ModuleCat.{u} R)) :
    NatTrans.CommShift (derivedRestrictTensorFlipObjIso a j M).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift (𝟙 ((canonicalDerivedTensorProductFunctor C).flip.obj
    ((totalDerivedExtensionScalars.{u, u, u} j).functor.obj M) ⋙
      (ModuleCat.restrictScalars.{u, u, u} a).mapDerivedCategory)) ℤ)

/-- For a complex `M` of `R`-modules, the canonical morphism from `K ⊗ᴸ_C (C ⊗ᴸ_R M)` to the
total tensor product of `K` with the termwise extension of scalars of `M`, natural in the complex
`K`. -/
def derivedTensorExtendToTotalComplex (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    DerivedCategory.Q ⋙ (canonicalDerivedTensorProductFunctor C).flip.obj
        ((totalDerivedExtensionScalars.{u, u, u} j).functor.obj (DerivedCategory.Q.obj M)) ⟶
      (totalBifunctor (curriedTensor (ModuleCat.{u} C))).flip.obj
        ((mapCochainComplex j).obj M) ⋙ DerivedCategory.Q :=
  Functor.whiskerLeft DerivedCategory.Q ((canonicalDerivedTensorProductFunctor
      C).flip.map ((extendScalarsComparison j).app M)) ≫
    derivedTensorToTotalComplex ((mapCochainComplex j).obj M)

/-- The morphism `derivedTensorExtendToTotalComplex` commutes with the shifts. -/
instance instCommShiftDerivedTensorExtendToTotalComplex (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    NatTrans.CommShift (derivedTensorExtendToTotalComplex j M) ℤ := by
  have : NatTrans.CommShift (Functor.whiskerLeft (DerivedCategory.Q (C := ModuleCat.{u} C))
      ((canonicalDerivedTensorProductFunctor C).flip.map
        ((extendScalarsComparison j).app M))) ℤ := inferInstance
  dsimp only [derivedTensorExtendToTotalComplex]
  infer_instance

/-- The first step of `derivedRestrictTensorToComplex`: over `C`. -/
def derivedRestrictTensorToComplexTensor (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    DerivedCategory.Q ⋙ (derivedRestrictTensor a j).flip.obj (DerivedCategory.Q.obj M) ⟶
      ((totalBifunctor (curriedTensor (ModuleCat.{u} C))).flip.obj
        ((mapCochainComplex j).obj M) ⋙ DerivedCategory.Q) ⋙
          (ModuleCat.restrictScalars.{u, u, u} a).mapDerivedCategory :=
  Functor.whiskerLeft _ (derivedRestrictTensorFlipObjIso a j _).hom ≫
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (derivedTensorExtendToTotalComplex j M) _

/-- The morphism `derivedRestrictTensorToComplexTensor` commutes with the shifts. -/
instance instCommShiftDerivedRestrictTensorToComplexTensor
    (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    NatTrans.CommShift (derivedRestrictTensorToComplexTensor a j M) ℤ := by
  dsimp only [derivedRestrictTensorToComplexTensor]
  infer_instance

/-- The second step of `derivedRestrictTensorToComplex`: restriction along `a`. -/
def derivedRestrictTensorToComplexRestrict (L : CochainComplex (ModuleCat.{u} C) ℤ) :
    ((totalBifunctor (curriedTensor (ModuleCat.{u} C))).flip.obj L ⋙
        DerivedCategory.Q) ⋙ (ModuleCat.restrictScalars.{u, u, u} a).mapDerivedCategory ⟶
      ((totalBifunctor (curriedTensor (ModuleCat.{u} C))).flip.obj L ⋙
        (ModuleCat.restrictScalars.{u, u, u} a).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
          DerivedCategory.Q :=
  (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ (ModuleCat.restrictScalars.{u, u, u} a).mapDerivedCategoryFactors.hom ≫
    (Functor.associator _ _ _).inv

/-- The morphism `derivedRestrictTensorToComplexRestrict` commutes with the shifts. -/
instance instCommShiftDerivedRestrictTensorToComplexRestrict
    (L : CochainComplex (ModuleCat.{u} C) ℤ) :
    NatTrans.CommShift (derivedRestrictTensorToComplexRestrict a L) ℤ := by
  dsimp only [derivedRestrictTensorToComplexRestrict]
  infer_instance

/-- For a complex `M` of `R`-modules, the canonical morphism from `K ⊗ᴸ_C (C ⊗ᴸ_R M)` to the complex
`K ⊗_R M` over `A`, natural in the complex `K`. -/
def derivedRestrictTensorToComplex (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    DerivedCategory.Q ⋙ (derivedRestrictTensor a j).flip.obj (DerivedCategory.Q.obj M) ⟶
      restrictTensorFunctor a j M ⋙ DerivedCategory.Q :=
  derivedRestrictTensorToComplexTensor a j M ≫ derivedRestrictTensorToComplexRestrict a _

/-- The morphism `derivedRestrictTensorToComplex` commutes with the shifts. -/
instance instCommShiftDerivedRestrictTensorToComplex (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    NatTrans.CommShift (derivedRestrictTensorToComplex a j M) ℤ :=
  inferInstanceAs (NatTrans.CommShift (derivedRestrictTensorToComplexTensor a j M ≫
    derivedRestrictTensorToComplexRestrict a ((mapCochainComplex j).obj M)) ℤ)

/-- The diagram chase in the proof of `derivedRestrictTensorToComplex_app`. -/
private lemma derivedRestrictTensorToComplex_app_diagram {𝒟 : Type*} [Category* 𝒟] {X Y Z : 𝒟}
    (x : X ⟶ Y) (y : Y ⟶ Z) : (𝟙 _ ≫ 𝟙 _ ≫ x) ≫ 𝟙 _ ≫ y ≫ 𝟙 _ = x ≫ y := by
  simp only [Category.id_comp, Category.comp_id]

/-- The morphism `derivedRestrictTensorToComplex a j M` is the canonical morphism
`derivedRestrictTensorComparison a j` at `M`. -/
lemma derivedRestrictTensorToComplex_app (K : CochainComplex (ModuleCat.{u} C) ℤ)
    (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    (derivedRestrictTensorToComplex a j M).app K =
      ((derivedRestrictTensorComparison a j).app K).app M :=
  derivedRestrictTensorToComplex_app_diagram _ _

end CochainComplex.ExtendScalars
