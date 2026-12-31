/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.DerivedCategories.HomotopyCategory.KFlatNatTransCommShift
public import Preliminaries.MoreOnAlgebra.DerivedTensorProduct.DerivedExtensionScalars
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTotalComp

/-!
# Composition of derived extensions of scalars, and shifts

For homomorphisms `f : R → S` and `g : S → T` of commutative rings, AxiomMath's
`DCAG.DerivedExtensionScalarsComp.derivedExtensionScalarsCompIso` is the isomorphism
`T ⊗ᴸ_S (S ⊗ᴸ_R X) ≅ T ⊗ᴸ_R X`, natural in `X` in `D(R)`.  It commutes with the shifts.

## Main results

* `DCAG.DerivedExtensionScalarsComp.instCommShiftDerivedExtensionScalarsCompIsoHom`: the
  statement.
-/

@[expose] public section

open CategoryTheory CochainComplex.DerivedExtensionScalars

universe u

noncomputable section

namespace DCAG.DerivedExtensionScalarsComp

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T)

/-- The canonical morphism from `T ⊗ᴸ_S (S ⊗ᴸ_R K)` to the complex `T ⊗_R K`, natural in the complex
`K`. -/
def derivedExtensionScalarsCompToComplex :
    DerivedCategory.Q ⋙ (totalDerivedExtensionScalars.{u, u, u} f).functor ⋙
        (totalDerivedExtensionScalars.{u, u, u} g).functor ⟶
      (ModuleCat.extendScalars.{u, u, u} (g.comp f)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q :=
  (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (extendScalarsComparison f) _ ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ (extendScalarsComparison g) ≫
      (Functor.associator _ _ _).inv ≫ Functor.whiskerRight
        (Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp.{u, u} f g).symm
          (ComplexShape.up ℤ)).hom DerivedCategory.Q

/-- The morphism `derivedExtensionScalarsCompToComplex` commutes with the shifts. -/
instance instCommShiftDerivedExtensionScalarsCompToComplex :
    NatTrans.CommShift (derivedExtensionScalarsCompToComplex f g) ℤ := by
  dsimp only [derivedExtensionScalarsCompToComplex]
  infer_instance

/-- The diagram chase in the proof of `derivedExtensionScalarsCompToComplex_app`. -/
private lemma compToComplex_app_diagram {𝒟 : Type*} [Category* 𝒟] {X Y Z W : 𝒟} (x : X ⟶ Y)
    (y : Y ⟶ Z) (z : Z ⟶ W) : 𝟙 _ ≫ x ≫ 𝟙 _ ≫ y ≫ 𝟙 _ ≫ z = x ≫ y ≫ z := by
  simp only [Category.id_comp]

/-- **Derived extension of scalars composes, compatibly with shifts.**  The isomorphism
`T ⊗ᴸ_S (S ⊗ᴸ_R X) ≅ T ⊗ᴸ_R X` (AxiomMath's `derivedExtensionScalarsCompIso`) commutes with the
shifts of `X`. -/
instance instCommShiftDerivedExtensionScalarsCompIsoHom :
    NatTrans.CommShift (derivedExtensionScalarsCompIso f g).hom ℤ :=
  CochainComplex.KFlatBifunctor.commShift_of_comp_eq_of_kFlat _ (extendScalarsComparison (g.comp f))
    (derivedExtensionScalarsCompToComplex f g)
    (fun K hK ↦ isIso_extendScalarsComparison_app _ K hK) fun K _ ↦
      (derivedExtensionScalarsCompIso_hom_app_comp_comparison f g K).trans
        (compToComplex_app_diagram _ _ _).symm

variable {f g} {e : R →+* T} (h : g.comp f = e)

/-- The isomorphism `T ⊗ᴸ_S (S ⊗ᴸ_R X) ≅ T ⊗ᴸ_R X` for `T` regarded as an `R`-algebra through a
homomorphism `e = g ∘ f`. -/
def derivedExtensionScalarsCompIso' :
    (totalDerivedExtensionScalars.{u, u, u} f).functor ⋙
        (totalDerivedExtensionScalars.{u, u, u} g).functor ≅
      (totalDerivedExtensionScalars.{u, u, u} e).functor :=
  h ▸ derivedExtensionScalarsCompIso f g

/-- The isomorphism `derivedExtensionScalarsCompIso'` commutes with the shifts. -/
instance instCommShiftDerivedExtensionScalarsCompIso'Hom :
    NatTrans.CommShift (derivedExtensionScalarsCompIso' h).hom ℤ := by
  subst h
  exact instCommShiftDerivedExtensionScalarsCompIsoHom f g

end DCAG.DerivedExtensionScalarsComp
