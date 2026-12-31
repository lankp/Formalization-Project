/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons

/-!
# Representatives of the image of an object under an exact functor

For an exact functor $F$ between abelian categories and a complex $A$ which represents an object
$K$ of the derived category, the complex $F(A)$ represents the image of $K$ under the functor
induced by $F$, compatibly with the composition of exact functors.

## Main definitions

* `CategoryTheory.Functor.mapDerivedCategoryModelIso`: the isomorphism $Q(F(A)) \cong F(K)$.

## Main results

* `CategoryTheory.Functor.mapDerivedCategoryModelIso_comp`: the compatibility with composition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace DCAG.DerivedCategoryComparisons

variable {C₁ C₂ C₃ : Type*} [Category C₁] [Abelian C₁] [Category C₂] [Abelian C₂] [Category C₃]
  [Abelian C₃] [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃]
  (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The composition isomorphism of the functors induced by two exact functors, at the class of a
complex, is compatible with the descriptions of the three functors on complexes. -/
theorem mapDerivedCategoryCompIso_hom_comp_factors
    (A : CochainComplex C₁ ℤ) :
    (mapDerivedCategoryCompIso F G).hom.app (DerivedCategory.Q.obj A) ≫
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app A) ≫
        G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj A) =
      (F ⋙ G).mapDerivedCategoryFactors.hom.app A := by
  have h := mapDerivedCategoryCompIso_inv_app_Q F G A
  rw [← cancel_mono ((F ⋙ G).mapDerivedCategoryFactors.inv.app A), Iso.hom_inv_id_app]
  exact (Category.assoc _ _ _).trans ((whisker_eq _ ((Category.assoc _ _ _).trans h.symm)).trans
    (Iso.hom_inv_id_app _ _))

end DCAG.DerivedCategoryComparisons

namespace CategoryTheory.Functor

open DCAG.DerivedCategoryComparisons renaming mapDerivedCategoryCompIso → compIso

/-- For an exact functor $F$ and a complex $A$ representing an object $K$ of the derived category,
the complex $F(A)$ represents the image of $K$ under the functor induced by $F$. -/
def mapDerivedCategoryModelIso {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {K : DerivedCategory C} {A : CochainComplex C ℤ} (eA : DerivedCategory.Q.obj A ≅ K) :
    DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj A) ≅
      F.mapDerivedCategory.obj K :=
  (F.mapDerivedCategoryFactors.app A).symm ≪≫ F.mapDerivedCategory.mapIso eA

/-- The isomorphism $Q(F(A)) \cong F(K)$ is the canonical isomorphism $Q(F(A)) \cong F(Q(A))$
followed by the image under $F$ of $Q(A) \cong K$. -/
theorem mapDerivedCategoryModelIso_hom {C D : Type*} [Category C] [Abelian C] [Category D]
    [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {K : DerivedCategory C} {A : CochainComplex C ℤ} (eA : DerivedCategory.Q.obj A ≅ K) :
    (F.mapDerivedCategoryModelIso eA).hom =
      F.mapDerivedCategoryFactors.inv.app A ≫ F.mapDerivedCategory.map eA.hom :=
  rfl

variable {C₁ C₂ C₃ : Type*} [Category C₁] [Abelian C₁] [Category C₂] [Abelian C₂] [Category C₃]
  [Abelian C₃] [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃]
  (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The representatives of `CategoryTheory.Functor.mapDerivedCategoryModelIso` are compatible with
the composition of exact functors. -/
theorem mapDerivedCategoryModelIso_comp
    {K : DerivedCategory C₁} {A : CochainComplex C₁ ℤ} (eA : DerivedCategory.Q.obj A ≅ K) :
    (F ⋙ G).mapDerivedCategoryModelIso eA ≪≫ (compIso F G).app K =
      G.mapDerivedCategoryModelIso (F.mapDerivedCategoryModelIso eA) := by
  have h : (F ⋙ G).mapDerivedCategoryFactors.inv.app A ≫
      (compIso F G).hom.app (DerivedCategory.Q.obj A) =
      G.mapDerivedCategoryFactors.inv.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj A) ≫
        G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app A) := by
    rw [DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso_hom_app_Q,
      Iso.inv_hom_id_app_assoc]
  ext
  simp only [mapDerivedCategoryModelIso, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom,
    Functor.mapIso_hom, Functor.map_comp, Category.assoc, NatTrans.naturality, Functor.comp_map]
  rw [reassoc_of% h]

end CategoryTheory.Functor
