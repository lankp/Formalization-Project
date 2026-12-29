/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Exact functors and morphisms from a module to a complex

A morphism `c : M ⟶ K⁰` with `c ≫ d = 0` is a morphism of complexes `M[0] ⟶ K`.  An exact functor
`F` maps it to the morphism given by `F(c)`, also on derived categories.

## Main results

* `CategoryTheory.Functor.mapDerivedCategory_map_mkHomFromSingle`: the statement on derived
  categories.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

/-- If `f = a ≫ b ≫ c` and `F(b)` factors as `t ≫ q ≫ k`, then `F(f)` is
`F(a) ≫ t ≫ q ≫ k ≫ F(c)`. -/
theorem comp_eq_map_of_eq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X₀ X₁ X₂ X₃ : C} {f : X₀ ⟶ X₃} {a : X₀ ⟶ X₁} {b : X₁ ⟶ X₂} {c : X₂ ⟶ X₃} (h : f = a ≫ b ≫ c)
    {Y₁ Y₂ : D} {t : F.obj X₁ ⟶ Y₁} {q : Y₁ ⟶ Y₂} {k : Y₂ ⟶ F.obj X₂} (hk : t ≫ q ≫ k = F.map b) :
    F.map a ≫ t ≫ q ≫ k ≫ F.map c = F.map f := by
  rw [h, F.map_comp, F.map_comp, ← hk]
  simp only [Category.assoc]

variable {C D : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] [Category* D] [Abelian D]
  [HasDerivedCategory D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]

omit [HasDerivedCategory C] [HasDerivedCategory D] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] in
/-- An additive functor maps the morphism of complexes `M[0] ⟶ K` given by `c : M ⟶ K⁰` to the one
given by `F(c)`. -/
private theorem mapHomologicalComplex_map_mkHomFromSingle {M : C} {K : CochainComplex C ℤ}
    (c : M ⟶ K.X 0) (hc : ∀ j, (ComplexShape.up ℤ).Rel 0 j → c ≫ K.d 0 j = 0)
    (hc' : ∀ j, (ComplexShape.up ℤ).Rel 0 j →
      F.map c ≫ ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).d 0 j = 0) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (HomologicalComplex.mkHomFromSingle c hc) =
      (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app M ≫
        HomologicalComplex.mkHomFromSingle (F.map c) hc' := by
  refine (Iso.inv_comp_eq ((HomologicalComplex.singleMapHomologicalComplex F
    (ComplexShape.up ℤ) 0).app M)).1 (HomologicalComplex.from_single_hom_ext ?_)
  simp [HomologicalComplex.singleMapHomologicalComplex_inv_app_self, ← Functor.map_comp]

/-- Let `F` be an exact functor and let `c : M ⟶ K⁰` be a morphism with `c ≫ d = 0`.  Then the
functor induced by `F` on derived categories maps `c : M[0] ⟶ K` to `F(c) : F(M)[0] ⟶ F(K)`. -/
theorem mapDerivedCategory_map_mkHomFromSingle {M : C} {K : CochainComplex C ℤ} (c : M ⟶ K.X 0)
    (hc : ∀ j, (ComplexShape.up ℤ).Rel 0 j → c ≫ K.d 0 j = 0) :
    ∃ hc' : ∀ j, (ComplexShape.up ℤ).Rel 0 j →
        F.map c ≫ ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).d 0 j = 0,
      F.mapDerivedCategory.map (DerivedCategory.Q.map (HomologicalComplex.mkHomFromSingle c hc)) =
        (F.mapDerivedCategorySingleFunctor 0).hom.app M ≫
          DerivedCategory.Q.map (HomologicalComplex.mkHomFromSingle (F.map c) hc') ≫
            F.mapDerivedCategoryFactors.inv.app K := by
  have hc' (j : ℤ) (hj : (ComplexShape.up ℤ).Rel 0 j) :
      F.map c ≫ ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).d 0 j = 0 :=
    (F.map_comp _ _).symm.trans ((congrArg F.map (hc j hj)).trans (F.map_zero _ _))
  refine ⟨hc', ?_⟩
  have h₁ := F.mapDerivedCategoryFactors_hom_naturality (HomologicalComplex.mkHomFromSingle c hc)
  have h₂ : (F.mapDerivedCategorySingleFunctor 0).hom.app M =
      F.mapDerivedCategoryFactors.hom.app _ ≫ DerivedCategory.Q.map
        ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app M) :=
    (Iso.inv_comp_eq (F.mapDerivedCategoryFactors.app _)).1
      (F.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app M)
  rw [F.mapHomologicalComplex_map_mkHomFromSingle c hc hc', Functor.map_comp] at h₁
  refine ((Iso.eq_comp_inv (F.mapDerivedCategoryFactors.app K)).2 (h₁.trans ?_)).trans
    (Category.assoc _ _ _)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₂.symm)

end CategoryTheory.Functor
