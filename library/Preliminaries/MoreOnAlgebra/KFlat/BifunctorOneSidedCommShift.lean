/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.Grp.AB
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorCommShiftTwoInstances
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSided
import Preliminaries.MoreOnAlgebra.KFlat.BifunctorComparisonOneVariable
import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSidedComparison

/-!
# The one-sided comparison of a derived bifunctor and the shift

The derived bifunctor of `F : A ⥤ B ⥤ D` is computed by the total complex of `F(K, L)` for K-flat
`L` (`CochainComplex.KFlatBifunctor.comparisonRight`).  This isomorphism commutes with the shifts.

## Main results

* `CochainComplex.KFlatBifunctor.comparisonRight_commShift_left`: with the shift of `K`.
* `CochainComplex.KFlatBifunctor.comparisonRight_commShift_right`: with the shift of `L`.
-/

public section

open CategoryTheory Limits

namespace CochainComplex.KFlatBifunctor

variable {A B D : Type*} [Category* A] [Category* B] [Category* D] [Abelian A] [Abelian B]
  [Abelian D] (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ)) (K₂ : HomologicalComplex B (.up ℤ)),
    K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory D]
  [(kFlatQLeft F).IsLocalization (kFlatQuasiIsoLeft F)]
  [(kFlatQ F).IsLocalization (kFlatQuasiIso F)]

/-- Cancelling an epimorphism `a` from an equation, against a commuting square through `a`. -/
private lemma eq_of_epi_comp {C : Type*} [Category* C] {P P' Y M N : C} (a : P ⟶ P') [Epi a]
    {y : P ⟶ Y} {z : Y ⟶ M} {w : M ⟶ N} {x : P' ⟶ M} {l : P' ⟶ N}
    (h : a ≫ l = y ≫ z ≫ w) (hφ : a ≫ x = y ≫ z) : l = x ≫ w := by
  rw [← cancel_epi a, h, ← Category.assoc, ← hφ, Category.assoc]

/-- The comparison `K ⊗ᴸ L ≅ K ⊗ L` commutes with the shift of `K`. -/
theorem comparisonRight_commShift_left (K : CochainComplex A ℤ) (L : CochainComplex B ℤ)
    (hK : KFlatLeft F K) (hL : KFlat F L) (n : ℤ) :
    ((derivedBifunctor F).map ((DerivedCategory.Q.commShiftIso n).inv.app K)).app
          (DerivedCategory.Q.obj L) ≫
        (comparisonRight F (K⟦n⟧) L hL).hom ≫
        DerivedCategory.Q.map (((F.map₂CochainComplex.flip.obj L).commShiftIso n).hom.app K) ≫
        (DerivedCategory.Q.commShiftIso n).hom.app ((F.map₂CochainComplex.obj K).obj L) =
      (((derivedBifunctor F).flip.obj (DerivedCategory.Q.obj L)).commShiftIso n).hom.app
          (DerivedCategory.Q.obj K) ≫
        (comparisonRight F K L hL).hom⟦n⟧' := by
  have := comparisonFirst_commShift F L hL
  have h := NatTrans.shift_app_comm (comparisonFirst F L hL).hom n
    (⟨K, hK⟩ : (kFlatComplexesLeft F).FullSubcategory)
  simp only [Functor.commShiftIso_comp_hom_app] at h
  rw [comparisonFirst_hom_app, comparisonFirst_hom_app, ← comparisonRight_eq_comparison,
    ← comparisonRight_eq_comparison] at h
  simp only [Functor.map_comp, Category.assoc] at h
  have h' := eq_of_epi_comp _ h (comparisonRight_naturality_left F
    ((Functor.commShiftIso (kFlatComplexesLeft F).ι n).hom.app ⟨K, hK⟩) L hL)
  have e : ((derivedBifunctor F).map ((DerivedCategory.Q.commShiftIso n).inv.app K)).app
      (DerivedCategory.Q.obj L) ≫ ((derivedBifunctor F).map
        ((DerivedCategory.Q.commShiftIso n).hom.app K)).app (DerivedCategory.Q.obj L) = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
      NatTrans.id_app]
  refine (congrArg (_ ≫ ·) h'.symm).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ _) e).trans (Category.id_comp _)

/-- The comparison `K ⊗ᴸ L ≅ K ⊗ L` commutes with the shift of `L`. -/
theorem comparisonRight_commShift_right (K : CochainComplex A ℤ) (L : CochainComplex B ℤ)
    (hK : KFlatLeft F K) (hL : KFlat F L) (n : ℤ) (hL' : KFlat F (L⟦n⟧)) :
    ((derivedBifunctor F).obj (DerivedCategory.Q.obj K)).map
          ((DerivedCategory.Q.commShiftIso n).inv.app L) ≫
        (comparisonRight F K (L⟦n⟧) hL').hom ≫
        DerivedCategory.Q.map (((F.map₂CochainComplex.obj K).commShiftIso n).hom.app L) ≫
        (DerivedCategory.Q.commShiftIso n).hom.app ((F.map₂CochainComplex.obj K).obj L) =
      (((derivedBifunctor F).obj (DerivedCategory.Q.obj K)).commShiftIso n).hom.app
          (DerivedCategory.Q.obj L) ≫
        (comparisonRight F K L hL).hom⟦n⟧' := by
  have := comparisonSecond_commShift F K hK
  have h := NatTrans.shift_app_comm (comparisonSecond F K hK).hom n
    (⟨L, hL⟩ : (kFlatComplexes F).FullSubcategory)
  simp only [Functor.commShiftIso_comp_hom_app] at h
  rw [comparisonSecond_hom_app, comparisonSecond_hom_app, ← comparisonRight_eq_comparison,
    ← comparisonRight_eq_comparison] at h
  simp only [Functor.map_comp, Category.assoc] at h
  have h' := eq_of_epi_comp _ h (comparisonRight_naturality_right F K
    ((Functor.commShiftIso (kFlatComplexes F).ι n).hom.app ⟨L, hL⟩) _ hL')
  have e : ((derivedBifunctor F).obj (DerivedCategory.Q.obj K)).map
      ((DerivedCategory.Q.commShiftIso n).inv.app L) ≫
        ((derivedBifunctor F).obj (DerivedCategory.Q.obj K)).map
          ((DerivedCategory.Q.commShiftIso n).hom.app L) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  refine (congrArg (_ ≫ ·) h'.symm).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ _) e).trans (Category.id_comp _)

end CochainComplex.KFlatBifunctor

end
