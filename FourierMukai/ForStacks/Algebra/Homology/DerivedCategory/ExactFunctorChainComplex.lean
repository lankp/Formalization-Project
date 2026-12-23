/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import StacksFrontier.Algebra.Homology.DerivedCategory.ExactFunctorExtendHomology
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomologyFactorsh

/-!
# Exact functors and chain complexes in the derived category

Let `F : C₁ ⥤ C₂` be an exact functor between abelian categories, `K` a chain complex in `C₂` and
`L` a chain complex in `C₁`.  A morphism of chain complexes `φ : K ⟶ F(L)` induces a morphism
`K ⟶ F(L)` in the derived category of `C₂`, where `K` and `L` are seen as cochain complexes in
degrees `≤ 0`.  On cohomology in degree `-n` it is `Hₙ(φ)`, followed by the comparison of
`Hₙ(F(L))` with `F(Hₙ(L))`.

## Main definitions

* `DerivedCategory.homologyExtendIso`: the isomorphism `H⁻ⁿ(K) ≅ Hₙ(K)`.
* `CategoryTheory.Functor.extendToMapDerivedCategory`: the morphism of the derived category
  induced by `φ : K ⟶ F(L)`.

## Main results

* `CategoryTheory.Functor.homologyFunctor_map_extendToMapDerivedCategory`: its effect on
  cohomology.
-/

open CategoryTheory Category Limits DerivedCategory Stacks.DerivedIndexing

universe w₁ w₂ v₁ v₂ u₁ u₂

noncomputable section

namespace DerivedCategory

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]

/-- The cohomology in degree `-n` of a chain complex `K`, seen as an object of the derived
category, is the homology of `K` in degree `n`. -/
def homologyExtendIso (K : ChainComplex C ℕ) (n : ℕ) :
    (homologyFunctor C (-(n : ℤ))).obj (Q.obj (K.extend ComplexShape.embeddingDownNat)) ≅
      K.homology n :=
  (homologyFunctorFactors C (-(n : ℤ))).app _ ≪≫
    K.extendHomologyIso ComplexShape.embeddingDownNat rfl

lemma homologyExtendIso_hom (K : ChainComplex C ℕ) (n : ℕ) :
    (homologyExtendIso K n).hom = (homologyFunctorFactors C (-(n : ℤ))).hom.app _ ≫
      (K.extendHomologyIso ComplexShape.embeddingDownNat rfl).hom :=
  rfl

/-- The isomorphism `H⁻ⁿ(K) ≅ Hₙ(K)` is natural in the chain complex `K`. -/
@[reassoc]
lemma homologyExtendIso_hom_naturality {K L : ChainComplex C ℕ} (φ : K ⟶ L) (n : ℕ) :
    (homologyFunctor C (-(n : ℤ))).map
        (Q.map (HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat)) ≫
          (homologyExtendIso L n).hom =
      (homologyExtendIso K n).hom ≫ HomologicalComplex.homologyMap φ n := by
  have h₁ := homologyFunctorFactors_hom_naturality
    (HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat) (-(n : ℤ))
  have h₂ := HomologicalComplex.extendHomologyIso_hom_naturality φ
    ComplexShape.embeddingDownNat (j := n) (j' := -(n : ℤ)) rfl
  rw [homologyExtendIso_hom, homologyExtendIso_hom]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

end DerivedCategory

namespace CategoryTheory.Functor

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

omit [HasDerivedCategory C₁] [HasDerivedCategory C₂] in
/-- The comparison of `Hⁿ(F(K))` with `F(Hⁿ(K))` is natural in the complex `K`. -/
@[reassoc]
lemma homologyMap_comp_mapExactHomologyIso_hom {ι : Type*} {c : ComplexShape ι}
    {K L : HomologicalComplex C₁ c} (χ : K ⟶ L) (n : ι) :
    HomologicalComplex.homologyMap ((F.mapHomologicalComplex c).map χ) n ≫
        (mapExactHomologyIso F L n).hom =
      (mapExactHomologyIso F K n).hom ≫ F.map (HomologicalComplex.homologyMap χ n) :=
  ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor C₁ c n).map χ) F

/-- The diagram chase in the proof of
`map_mapDerivedCategoryFactors_inv_app_comp_mapDerivedCategoryHomologyIso_hom_app`. -/
private lemma mapDerivedCategoryHomologyIso_diagram {𝒟 : Type*} [Category* 𝒟] {A B D E G : 𝒟}
    (i : A ⟶ B) (j : B ⟶ A) (x : A ⟶ D) (y : D ⟶ E) (z : E ⟶ G) (z' : G ⟶ E) (h₁ : i ≫ j = 𝟙 A)
    (h₂ : z ≫ z' = 𝟙 E) : i ≫ (j ≫ x ≫ y ≫ z) ≫ z' = x ≫ y := by
  simp only [assoc, h₂, comp_id, reassoc_of% h₁]

/-- On the image in the derived category of a complex `M`, the comparison of `Hⁿ(F(M))` with
`F(Hⁿ(M))` is the one of complexes. -/
lemma map_mapDerivedCategoryFactors_inv_app_comp_mapDerivedCategoryHomologyIso_hom_app
    (n : ℤ) (M : CochainComplex C₁ ℤ) :
    (homologyFunctor C₂ n).map (F.mapDerivedCategoryFactors.inv.app M) ≫
        (F.mapDerivedCategoryHomologyIso n).hom.app (Q.obj M) ≫
          F.map ((homologyFunctorFactors C₁ n).hom.app M) =
      (homologyFunctorFactors C₂ n).hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≫
        (mapExactHomologyIso F M n).hom := by
  have h := F.mapDerivedCategoryHomologyIso_hom_app_Q n M
  have e₁ : F.map ((homologyFunctorFactors C₁ n).inv.app M) ≫
      F.map ((homologyFunctorFactors C₁ n).hom.app M) = 𝟙 _ := by
    rw [← F.map_comp, Iso.inv_hom_id_app]
    exact F.map_id _
  have e₂ : (homologyFunctor C₂ n).map (F.mapDerivedCategoryFactors.inv.app M) ≫
      (homologyFunctor C₂ n).map (F.mapDerivedCategoryFactors.hom.app M) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app]
    exact Functor.map_id _ _
  exact (congrArg (fun w ↦ (homologyFunctor C₂ n).map (F.mapDerivedCategoryFactors.inv.app M) ≫
    w ≫ F.map ((homologyFunctorFactors C₁ n).hom.app M)) h).trans
      (mapDerivedCategoryHomologyIso_diagram _ _ _ _ _ _ e₂ e₁)

variable {K : ChainComplex C₂ ℕ} {L : ChainComplex C₁ ℕ}
  (φ : K ⟶ (F.mapHomologicalComplex _).obj L)

/-- The morphism `K ⟶ F(L)` of the derived category induced by a morphism of chain complexes
`φ : K ⟶ F(L)`, for an exact functor `F`. -/
def extendToMapDerivedCategory :
    Q.obj (K.extend ComplexShape.embeddingDownNat) ⟶
      F.mapDerivedCategory.obj (Q.obj (L.extend ComplexShape.embeddingDownNat)) :=
  Q.map (HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat ≫
      (mapExtendIso F ComplexShape.embeddingDownNat L).hom) ≫
    F.mapDerivedCategoryFactors.inv.app _

/-- The diagram chase in the proof of `homologyFunctor_map_extendToMapDerivedCategory`. -/
private lemma extendToMapDerivedCategory_diagram {𝒟 : Type*} [Category* 𝒟]
    {A B D E G T A' E' G' H H' : 𝒟} (q : A ⟶ B) (i : B ⟶ D) (w : D ⟶ E) (f₁ : E ⟶ G) (x₁ : G ⟶ T)
    (f₂ : B ⟶ A') (m : A' ⟶ G) (g : A ⟶ E') (r₁ : E' ⟶ G') (r₂ : G' ⟶ A') (x₂ : E' ⟶ H)
    (x₃ : G' ⟶ H') (hφ : H ⟶ H') (m' : H' ⟶ T) (e₁ : i ≫ w ≫ f₁ = f₂ ≫ m)
    (e₂ : q ≫ f₂ = g ≫ r₁ ≫ r₂) (e₃ : r₂ ≫ m ≫ x₁ = x₃ ≫ m') (e₄ : r₁ ≫ x₃ = x₂ ≫ hφ) :
    (q ≫ i) ≫ w ≫ f₁ ≫ x₁ = (g ≫ x₂) ≫ hφ ≫ m' := by
  rw [assoc, reassoc_of% e₁, reassoc_of% e₂, e₃, reassoc_of% e₄, assoc]

/-- On cohomology in degree `-n`, the morphism of the derived category induced by
`φ : K ⟶ F(L)` is `Hₙ(φ)`, followed by the comparison of `Hₙ(F(L))` with `F(Hₙ(L))`. -/
lemma homologyFunctor_map_extendToMapDerivedCategory (n : ℕ) :
    (homologyFunctor C₂ (-(n : ℤ))).map (F.extendToMapDerivedCategory φ) ≫
        (F.mapDerivedCategoryHomologyIso (-(n : ℤ))).hom.app _ ≫
          F.map (homologyExtendIso L n).hom =
      (homologyExtendIso K n).hom ≫ HomologicalComplex.homologyMap φ n ≫
        (mapExactHomologyIso F L n).hom := by
  have h₁ := F.map_mapDerivedCategoryFactors_inv_app_comp_mapDerivedCategoryHomologyIso_hom_app
    (-(n : ℤ)) (L.extend ComplexShape.embeddingDownNat)
  have h₂ := homologyFunctorFactors_hom_naturality
    (HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat ≫
      (mapExtendIso F ComplexShape.embeddingDownNat L).hom) (-(n : ℤ))
  rw [HomologicalComplex.homologyMap_comp] at h₂
  have h₃ := homologyMap_mapExtendIso_hom_comp F ComplexShape.embeddingDownNat L
    (j := n) (j' := -(n : ℤ)) rfl
  have h₄ := HomologicalComplex.extendHomologyIso_hom_naturality φ
    ComplexShape.embeddingDownNat (j := n) (j' := -(n : ℤ)) rfl
  rw [extendToMapDerivedCategory, Functor.map_comp, homologyExtendIso_hom, homologyExtendIso_hom]
  exact (congrArg (fun w ↦ (_ ≫ _) ≫ _ ≫ w) (F.map_comp _ _)).trans
    (extendToMapDerivedCategory_diagram _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄)

end CategoryTheory.Functor
