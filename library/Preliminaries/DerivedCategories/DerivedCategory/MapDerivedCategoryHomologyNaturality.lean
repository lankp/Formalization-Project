/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomologyCompIso
import Preliminaries.DerivedCategories.ShortComplex.MapHomologyComp

/-!
# Cohomology of derived exact functors: natural transformations and composition

For an exact functor `F` between abelian categories, `Hⁿ(F(K))` is isomorphic to `F(Hⁿ(K))` for
`K` in the derived category.  This isomorphism is natural in `F` and compatible with the
composition of exact functors.

## Main results

* `CategoryTheory.NatTrans.homologyMap_mapDerivedCategory_app`: the naturality in the functor.
* `CategoryTheory.Functor.homologyMap_mapDerivedCategoryCompIso_hom_app`: the compatibility with
  composition.

## Tags

derived category, exact functor, cohomology
-/

public section

open CategoryTheory Category Limits

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

/-- A commutative diagram pasted from three squares. -/
private theorem paste_natTrans {D : Type*} [Category* D] {A₀ A₁ A₂ A₃ A₄ A₅ B₀ B₁ _B₂ B₃ : D}
    {a : A₀ ⟶ A₁} {q : A₁ ⟶ B₁} {b' : B₁ ⟶ B₀} {b : B₀ ⟶ B₁} (hb : b' ≫ b = 𝟙 _) {g : B₁ ⟶ _B₂}
    {g₀ : A₁ ⟶ A₂} {q' : A₂ ⟶ _B₂} (h₁ : q ≫ g = g₀ ≫ q') {m' : _B₂ ⟶ B₃} {m : A₂ ⟶ A₃}
    {t₀ : A₃ ⟶ B₃} (h₂ : q' ≫ m' = m ≫ t₀) {r' : B₃ ⟶ A₅} {r : A₃ ⟶ A₄} {t : A₄ ⟶ A₅}
    (h₃ : r ≫ t = t₀ ≫ r') :
    (a ≫ q ≫ b') ≫ b ≫ g ≫ m' ≫ r' = (a ≫ g₀ ≫ m ≫ r) ≫ t := by
  simp only [assoc, reassoc_of% hb, reassoc_of% h₁, reassoc_of% h₂, h₃]

/-- The diagram for the composition of two functors. -/
private theorem paste_comp {D : Type*} [Category* D] {A₀ A₁ A₂ A₃ A₄ A₅ A₆ B₁ C₀ C₁ C₂ : D}
    {a : A₀ ⟶ A₁} {b : A₁ ⟶ A₂} {q : A₂ ⟶ A₃} {c' : A₃ ⟶ C₀} {c : C₀ ⟶ A₃} (hc : c' ≫ c = 𝟙 _)
    {g : A₂ ⟶ A₄} {g' : A₃ ⟶ A₄} (h₁ : q ≫ g' = g) {m : A₄ ⟶ A₅} {m₁ : A₄ ⟶ B₁} {m₂ : B₁ ⟶ A₅}
    (h₂ : m = m₁ ≫ m₂) {r : A₅ ⟶ A₆} {i : A₀ ⟶ C₁} {i' : A₁ ⟶ C₂} {j : C₁ ⟶ C₂}
    (h₃ : a ≫ i' = i ≫ j) {k' : B₁ ⟶ C₂} {k : C₂ ⟶ B₁} (hk : k' ≫ k = 𝟙 _)
    (h₄ : i' = b ≫ g ≫ m₁ ≫ k') :
    (a ≫ b ≫ q ≫ c') ≫ c ≫ g' ≫ m ≫ r = i ≫ j ≫ k ≫ m₂ ≫ r := by
  rw [← reassoc_of% h₃, h₄, h₂]
  simp only [assoc, reassoc_of% hc, reassoc_of% h₁, reassoc_of% hk]

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]

/-- The isomorphism `Hⁿ(F(K)) ≅ F(Hⁿ(K))` is natural in the exact functor `F`. -/
@[reassoc]
theorem NatTrans.homologyMap_mapDerivedCategory_app {F G : C₁ ⥤ C₂} [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (τ : F ⟶ G) (n : ℤ) (K : DerivedCategory C₁) :
    (DerivedCategory.homologyFunctor C₂ n).map (τ.mapDerivedCategory.app K) ≫
        (G.mapDerivedCategoryHomologyFunctorIso n).hom.app K =
      (F.mapDerivedCategoryHomologyFunctorIso n).hom.app K ≫
        τ.app ((DerivedCategory.homologyFunctor C₁ n).obj K) := by
  suffices h : Functor.whiskerRight τ.mapDerivedCategory (DerivedCategory.homologyFunctor C₂ n) ≫
      (G.mapDerivedCategoryHomologyFunctorIso n).hom =
        (F.mapDerivedCategoryHomologyFunctorIso n).hom ≫
          Functor.whiskerLeft (DerivedCategory.homologyFunctor C₁ n) τ from congr($(h).app K)
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) fun P ↦ ?_
  have h₁ := (DerivedCategory.homologyFunctorFactors C₂ n).hom.naturality
    ((τ.mapHomologicalComplex (.up ℤ)).app P)
  have h₂ : ShortComplex.homologyMap ((P.sc n).mapNatTrans τ) ≫ ((P.sc n).mapHomologyIso G).hom =
      ((P.sc n).mapHomologyIso F).hom ≫ τ.app (P.sc n).homology := by
    rw [ShortComplex.homologyMap_mapNatTrans, assoc, assoc, Iso.inv_hom_id, comp_id]
  have h₃ := τ.naturality ((DerivedCategory.homologyFunctorFactors C₁ n).inv.app P)
  let H := DerivedCategory.homologyFunctor C₂ n
  have h₅ : H.map (τ.mapDerivedCategory.app (DerivedCategory.Q.obj P)) =
      H.map (F.mapDerivedCategoryFactors.hom.app P) ≫
        H.map (DerivedCategory.Q.map ((τ.mapHomologicalComplex (.up ℤ)).app P)) ≫
          H.map (G.mapDerivedCategoryFactors.inv.app P) := by
    rw [NatTrans.mapDerivedCategory_app_Q_obj, Functor.map_comp, Functor.map_comp]
  have h₆ : H.map (G.mapDerivedCategoryFactors.inv.app P) ≫
      H.map (G.mapDerivedCategoryFactors.hom.app P) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, Functor.map_id]
  exact (congrArg₂ (· ≫ ·) h₅ (G.mapDerivedCategoryHomologyFunctorIso_hom_app_Q n P)).trans
    ((paste_natTrans h₆ h₁ h₂ h₃).trans
      (congrArg (· ≫ _) (F.mapDerivedCategoryHomologyFunctorIso_hom_app_Q n P)).symm)

/-- The image under `G` of the isomorphism `Hⁿ(F(P)) ≅ F(Hⁿ(P))` for a complex `P`. -/
private theorem map_mapDerivedCategoryHomologyFunctorIso_hom_app_Q {C₃ : Type u₃}
    [Category.{v₃} C₃] (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (n : ℤ) (P : CochainComplex C₁ ℤ) :
    G.map ((F.mapDerivedCategoryHomologyFunctorIso n).hom.app (DerivedCategory.Q.obj P)) =
      G.map ((DerivedCategory.homologyFunctor C₂ n).map (F.mapDerivedCategoryFactors.hom.app P)) ≫
        G.map ((DerivedCategory.homologyFunctorFactors C₂ n).hom.app
          ((F.mapHomologicalComplex (.up ℤ)).obj P)) ≫
          G.map ((P.sc n).mapHomologyIso F).hom ≫
            G.map (F.map ((DerivedCategory.homologyFunctorFactors C₁ n).inv.app P)) := by
  rw [F.mapDerivedCategoryHomologyFunctorIso_hom_app_Q, Functor.map_comp, Functor.map_comp]
  exact congr(_ ≫ _ ≫ $(G.map_comp _ _))

/-- The image under a functor `H` of the isomorphism `R(G) ∘ R(F) ≅ R(G ∘ F)` at a complex `P`. -/
private theorem map_mapDerivedCategoryCompIso_hom_app_Q_obj {C₃ : Type u₃} [Category.{v₃} C₃]
    [Abelian C₃] [HasDerivedCategory.{w₃} C₃] {E : Type*} [Category* E] (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] [PreservesFiniteLimits (F ⋙ G)]
    [PreservesFiniteColimits (F ⋙ G)] (H : DerivedCategory C₃ ⥤ E) (P : CochainComplex C₁ ℤ) :
    H.map ((Functor.mapDerivedCategoryCompIso F G).hom.app (DerivedCategory.Q.obj P)) =
      H.map (G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app P)) ≫
        H.map (G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj P)) ≫
          H.map (DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
            (ComplexShape.up ℤ)).hom.app P)) ≫
            H.map ((F ⋙ G).mapDerivedCategoryFactors.inv.app P) := by
  rw [Functor.mapDerivedCategoryCompIso_hom_app_Q_obj, Functor.map_comp, Functor.map_comp,
    Functor.map_comp]

omit [HasDerivedCategory C₁] [HasDerivedCategory C₂] in
/-- The isomorphism of complexes `G(F(P)) ≅ (G ∘ F)(P)` is the identity on cohomology. -/
private theorem homologyFunctor_map_mapHomologicalComplexCompIso_hom {C₃ : Type u₃}
    [Category.{v₃} C₃] [Abelian C₃] [HasDerivedCategory.{w₃} C₃] (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃)
    [F.Additive] [G.Additive] (n : ℤ) (P : CochainComplex C₁ ℤ) :
    (DerivedCategory.homologyFunctor C₃ n).map (DerivedCategory.Q.map
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ)).hom.app P)) ≫
      (DerivedCategory.homologyFunctorFactors C₃ n).hom.app
        (((F ⋙ G).mapHomologicalComplex (.up ℤ)).obj P) =
      (DerivedCategory.homologyFunctorFactors C₃ n).hom.app
        ((G.mapHomologicalComplex (.up ℤ)).obj ((F.mapHomologicalComplex (.up ℤ)).obj P)) :=
  ((DerivedCategory.homologyFunctorFactors C₃ n).hom.naturality _).trans
    ((congrArg (_ ≫ ·) (HomologicalComplex.homologyMap_id _ n)).trans (comp_id _))

/-- The isomorphism `Hⁿ(F(K)) ≅ F(Hⁿ(K))` is compatible with the composition of exact functors. -/
@[reassoc]
theorem Functor.homologyMap_mapDerivedCategoryCompIso_hom_app {C₃ : Type u₃} [Category.{v₃} C₃]
    [Abelian C₃] [HasDerivedCategory.{w₃} C₃] (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] [PreservesFiniteLimits (F ⋙ G)] [PreservesFiniteColimits (F ⋙ G)]
    (n : ℤ) (K : DerivedCategory C₁) :
    (DerivedCategory.homologyFunctor C₃ n).map ((mapDerivedCategoryCompIso F G).hom.app K) ≫
        ((F ⋙ G).mapDerivedCategoryHomologyFunctorIso n).hom.app K =
      (G.mapDerivedCategoryHomologyFunctorIso n).hom.app (F.mapDerivedCategory.obj K) ≫
        G.map ((F.mapDerivedCategoryHomologyFunctorIso n).hom.app K) := by
  suffices h : Functor.whiskerRight (mapDerivedCategoryCompIso F G).hom
      (DerivedCategory.homologyFunctor C₃ n) ≫
        ((F ⋙ G).mapDerivedCategoryHomologyFunctorIso n).hom =
      Functor.whiskerLeft F.mapDerivedCategory (G.mapDerivedCategoryHomologyFunctorIso n).hom ≫
        Functor.whiskerRight (F.mapDerivedCategoryHomologyFunctorIso n).hom G from
    congr($(h).app K)
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) fun P ↦ ?_
  let H := DerivedCategory.homologyFunctor C₃ n
  let P' := (F.mapHomologicalComplex (.up ℤ)).obj P
  have h₁ := ShortComplex.mapHomologyIso_comp_hom (P.sc n) F G
  have h₂ := (G.mapDerivedCategoryHomologyFunctorIso n).hom.naturality
    (F.mapDerivedCategoryFactors.hom.app P)
  have h₃ := G.mapDerivedCategoryHomologyFunctorIso_hom_app_Q n P'
  have h₆ : H.map ((F ⋙ G).mapDerivedCategoryFactors.inv.app P) ≫
      H.map ((F ⋙ G).mapDerivedCategoryFactors.hom.app P) = 𝟙 _ :=
    (Iso.app _ _).inv_hom_id_map _
  have h₇ : G.map ((DerivedCategory.homologyFunctorFactors C₂ n).inv.app P') ≫
      G.map ((DerivedCategory.homologyFunctorFactors C₂ n).hom.app P') = 𝟙 _ :=
    (Iso.app _ _).inv_hom_id_map _
  exact (congrArg₂ (· ≫ ·)
    (map_mapDerivedCategoryCompIso_hom_app_Q_obj F G H P)
    ((F ⋙ G).mapDerivedCategoryHomologyFunctorIso_hom_app_Q n P)).trans
    ((paste_comp h₆ (homologyFunctor_map_mapHomologicalComplexCompIso_hom F G n P) h₁ h₂ h₇
      h₃).trans (congrArg (_ ≫ ·)
        (map_mapDerivedCategoryHomologyFunctorIso_hom_app_Q F G n P)).symm)

end CategoryTheory
