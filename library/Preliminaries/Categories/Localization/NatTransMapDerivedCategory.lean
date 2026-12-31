/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Localization/NatTransMapDerivedCategory.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Natural transformations of functors induced on derived categories

Let `η : F ⟶ G` be a natural transformation of exact functors between abelian categories. It induces
a natural transformation between the functors on the derived categories, which on `Q K` is `Q` of
the degreewise transformation. At an arbitrary object `Z` it is determined by its composite with a
morphism `Z ⟶ Q K`.

## Main results

* `CategoryTheory.NatTrans.mapDerivedCategory_app_comp`: its composite with a morphism `Z ⟶ Q K`
* `CategoryTheory.NatTrans.mapDerivedCategory_eq`: it is the only transformation with the given
  values at the objects `Q K`
* `CategoryTheory.NatTrans.isIso_mapDerivedCategory`: it is an isomorphism if `η` is -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Category

namespace CategoryTheory

universe v₁ v₂ u₁ u₂ w₁ w₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]

section

variable {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- Two natural transformations of derived functors agreeing on the image of the localization
are equal. -/
private theorem mapDerivedCategory_natTrans_ext {τ τ' : F.mapDerivedCategory ⟶ G.mapDerivedCategory}
    (h : ∀ K : CochainComplex C ℤ, τ.app (DerivedCategory.Q.obj K) =
      τ'.app (DerivedCategory.Q.obj K)) : τ = τ' :=
  Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) h

/-- A natural transformation that is the degreewise transformation at the objects `Q K` is the one
induced by `η`. -/
theorem NatTrans.mapDerivedCategory_eq (η : F ⟶ G)
    (τ : F.mapDerivedCategory ⟶ G.mapDerivedCategory)
    (hτ : ∀ K : CochainComplex C ℤ, τ.app (DerivedCategory.Q.obj K) =
      F.mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex η (ComplexShape.up ℤ)).app K) ≫
        G.mapDerivedCategoryFactors.inv.app K) :
    τ = NatTrans.mapDerivedCategory η :=
  mapDerivedCategory_natTrans_ext fun K ↦ by
    rw [hτ, NatTrans.mapDerivedCategory_app_Q_obj]

/-- The composite of the natural transformation induced by `η` at `Z` with a morphism `Z ⟶ Q K` is
computed by the degreewise transformation at `K`. -/
@[reassoc]
theorem NatTrans.mapDerivedCategory_app_comp (η : F ⟶ G) {Z : DerivedCategory C}
    {K : CochainComplex C ℤ} (h : Z ⟶ DerivedCategory.Q.obj K) :
    (NatTrans.mapDerivedCategory η).app Z ≫ G.mapDerivedCategory.map h =
      F.mapDerivedCategory.map h ≫ F.mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex η (ComplexShape.up ℤ)).app K) ≫
        G.mapDerivedCategoryFactors.inv.app K := by
  rw [← NatTrans.mapDerivedCategory_app_Q_obj η K, (NatTrans.mapDerivedCategory η).naturality h]

/-- The natural transformation induced by `η` at the image of an object of the homotopy category. -/
theorem NatTrans.mapDerivedCategory_app_Qh_comp (η : F ⟶ G)
    (M : HomotopyCategory C (ComplexShape.up ℤ)) :
    (NatTrans.mapDerivedCategory η).app (DerivedCategory.Qh.obj M) ≫
        G.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso C).hom.app M.as) =
      F.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso C).hom.app M.as) ≫
        F.mapDerivedCategoryFactors.hom.app M.as ≫
        DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex η (ComplexShape.up ℤ)).app M.as) ≫
        G.mapDerivedCategoryFactors.inv.app M.as :=
  NatTrans.mapDerivedCategory_app_comp η
    ((DerivedCategory.quotientCompQhIso C).hom.app M.as)

/-- The identity induces the identity. -/
@[simp]
theorem NatTrans.mapDerivedCategory_id :
    NatTrans.mapDerivedCategory (𝟙 F) = 𝟙 F.mapDerivedCategory :=
  mapDerivedCategory_natTrans_ext fun K ↦ by
    rw [NatTrans.mapDerivedCategory_app_Q_obj]; simp

/-- A composite of natural transformations induces the composite of the induced natural
transformations. -/
@[simp]
theorem NatTrans.mapDerivedCategory_comp {H : C ⥤ D} [H.Additive] [PreservesFiniteLimits H]
    [PreservesFiniteColimits H] (η : F ⟶ G) (θ : G ⟶ H) :
    NatTrans.mapDerivedCategory (η ≫ θ) =
      NatTrans.mapDerivedCategory η ≫ NatTrans.mapDerivedCategory θ :=
  mapDerivedCategory_natTrans_ext fun K ↦ by
    rw [NatTrans.mapDerivedCategory_app_Q_obj, NatTrans.comp_app,
      NatTrans.mapDerivedCategory_app_Q_obj, NatTrans.mapDerivedCategory_app_Q_obj]
    simp

/-- An isomorphism of exact functors induces an isomorphism of the functors on the derived
categories. -/
instance NatTrans.isIso_mapDerivedCategory (η : F ⟶ G) [IsIso η] :
    IsIso (NatTrans.mapDerivedCategory η) :=
  ⟨NatTrans.mapDerivedCategory (inv η), by
      rw [← NatTrans.mapDerivedCategory_comp, IsIso.hom_inv_id,
        NatTrans.mapDerivedCategory_id], by
      rw [← NatTrans.mapDerivedCategory_comp, IsIso.inv_hom_id,
        NatTrans.mapDerivedCategory_id]⟩

end

end CategoryTheory

end
