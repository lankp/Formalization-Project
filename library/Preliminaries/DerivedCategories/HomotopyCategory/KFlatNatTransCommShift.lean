/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedTensorProduct.DerivedTensorTotalComplex
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorComplexLocalization
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorComplexModelsShift

/-!
# Natural transformations determined on K-flat complexes, and shifts

Let `F` and `G` be functors on the derived category `D(R)` of modules over a commutative ring, and
let `η : F ⟶ G` be a natural transformation whose value on K-flat complexes is determined by an
equation `η ≫ β = γ`, for natural transformations `β` and `γ` on complexes which commute with the
shifts, where `β` is an isomorphism on K-flat complexes.  Then `η` commutes with the shifts, because
`D(R)` is the localization of the K-flat complexes at the quasi-isomorphisms.

## Main results

* `CochainComplex.KFlatBifunctor.commShift_of_comp_eq_of_kFlat`: the statement.
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace CochainComplex.KFlatBifunctor

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

/-- The diagram chase in the proof of `commShift_of_comp_eq_of_kFlat`. -/
private lemma commShift_of_comp_eq_diagram {𝒟 : Type*} [Category* 𝒟] {X Y Z : 𝒟} (η : X ⟶ Y)
    (β : Y ≅ Z) (γ : X ⟶ Z) (w : η ≫ β.hom = γ) : η = 𝟙 _ ≫ γ ≫ β.inv ≫ 𝟙 _ := by
  rw [Category.id_comp, Category.comp_id, ← w, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- A natural transformation `η : F ⟶ G` of functors on `D(R)` with `η_K ≫ β_K = γ_K` for all K-flat
complexes `K` commutes with the shifts, if `β` and `γ` do and `β_K` is an isomorphism for `K`
K-flat. -/
theorem commShift_of_comp_eq_of_kFlat {R : Type u} [CommRing R] {E : Type*} [Category* E]
    [HasShift E ℤ] {F G : DerivedCategory (ModuleCat.{u} R) ⥤ E} [F.CommShift ℤ] [G.CommShift ℤ]
    (η : F ⟶ G) {P : CochainComplex (ModuleCat.{u} R) ℤ ⥤ E} [P.CommShift ℤ]
    (β : DerivedCategory.Q ⋙ G ⟶ P) (γ : DerivedCategory.Q ⋙ F ⟶ P) [NatTrans.CommShift β ℤ]
    [NatTrans.CommShift γ ℤ] (hβ : ∀ K : CochainComplex (ModuleCat.{u} R) ℤ, K.KFlat →
      IsIso (β.app K))
    (h : ∀ K : CochainComplex (ModuleCat.{u} R) ℤ, K.KFlat →
      η.app (DerivedCategory.Q.obj K) ≫ β.app K = γ.app K) :
    NatTrans.CommShift η ℤ := by
  let ι := (kFlatComplexes (curriedTensor (ModuleCat.{u} R))).ι
  have : ∀ K, IsIso ((Functor.whiskerLeft ι β).app K) := fun K ↦ hβ K.obj K.property
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft ι β)
  let e := asIso (Functor.whiskerLeft ι β)
  have h₁ : NatTrans.CommShift e.hom ℤ :=
    inferInstanceAs (NatTrans.CommShift (Functor.whiskerLeft ι β) ℤ)
  have h₂ : NatTrans.CommShift e.inv ℤ := NatTrans.CommShift.of_iso_inv e ℤ
  refine Localization.natTrans_commShift_of_whiskerLeft
    (kFlatComplexQ (curriedTensor (ModuleCat.{u} R))) (kFlatComplexQuasiIso _) _ ?_
  have h₃ : Functor.whiskerLeft (kFlatComplexQ (curriedTensor (ModuleCat.{u} R))) η =
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft ι γ ≫ e.inv ≫
        (Functor.associator _ _ _).inv :=
    NatTrans.ext (funext fun K ↦ commShift_of_comp_eq_diagram _ (e.app K) _ (h K.obj K.property))
  rw [h₃]
  infer_instance

end CochainComplex.KFlatBifunctor
