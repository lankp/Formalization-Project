/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.ProjectiveBundleCohomology.TopRowPullback
public import SchemeTheory.CohomologyOfSchemes.FundamentalGroup.DualSectionsInfinitesimal
public import SchemeTheory.PropertiesOfSchemes.DualBiproduct
public import SchemeTheory.PropertiesOfSchemes.DualFiniteLocallyFreeReflexive
import SchemeTheory.ChowHomologyAndChernClasses.Modules.DualExactPairing

/-!
# Duals and pullbacks of morphisms of finite locally free modules

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_isColimit_pullback`: the pullback of the cokernel of a
  dual morphism.
* `AlgebraicGeometry.Scheme.Modules.dualMap_pullback_ne_zero`,
  `AlgebraicGeometry.Scheme.Modules.pullback_map_dualMap_ne_zero`: duals and pullbacks that are not
  zero.
-/

public noncomputable section

open DCAG CategoryTheory Limits AlgebraicGeometry
open DCAG.AlgebraicGeometry.ReflexiveModules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- A morphism to a finite locally free module is zero if its dual is. -/
theorem eq_zero_of_dualMap_eq_zero {A B : X.Modules}
    (hB : SheafOfModules.IsFiniteLocallyFree.{u, u, u} B) (α : A ⟶ B) (h : dualMap α = 0) :
    α = 0 := by
  have := isIso_toDoubleDual_of_isFiniteLocallyFree B
  rw [← Preadditive.IsIso.comp_right_eq_zero _ (toDoubleDual B), toDoubleDual_naturality,
    doubleDualMap, h, dualMap_zero, comp_zero]

/-- The dual of the pullback of a morphism to a finite locally free module is not zero if the
pullback is not. -/
theorem dualMap_pullback_ne_zero (q : X ⟶ Y) {A B : Y.Modules}
    (hB : SheafOfModules.IsFiniteLocallyFree.{u, u, u} B) (α : A ⟶ B)
    (h : (Scheme.Modules.pullback q).map α ≠ 0) : dualMap ((Scheme.Modules.pullback q).map α) ≠ 0 :=
  fun h' ↦ h (eq_zero_of_dualMap_eq_zero
    (VectorBundleKZero.isFiniteLocallyFree_pullback q _ hB) _ h')

/-- The pullback of a cokernel of the dual of a morphism `α` of finite locally free modules is a
cokernel of the dual of the pullback of `α`. -/
theorem exists_isColimit_pullback (q : X ⟶ Y) {A B G C : Y.Modules}
    (hA : SheafOfModules.IsFiniteLocallyFree.{u, u, u} A)
    (hB : SheafOfModules.IsFiniteLocallyFree.{u, u, u} B) (α : A ⟶ B) (c₀ : dualSheaf A ≅ G)
    (u₀ : G ⟶ C) (w₀ : (dualMap α ≫ c₀.hom) ≫ u₀ = 0)
    (hu₀ : IsColimit (CokernelCofork.ofπ u₀ w₀)) :
    ∃ (w : (dualMap ((Scheme.Modules.pullback q).map α) ≫
        ((DCAG.FundamentalGroup.pullbackDualSheafIso q A hA).symm ≪≫
          (Scheme.Modules.pullback q).mapIso c₀).hom) ≫ (Scheme.Modules.pullback q).map u₀ = 0),
      Nonempty (IsColimit (CokernelCofork.ofπ ((Scheme.Modules.pullback q).map u₀) w)) := by
  have : (Scheme.Modules.pullback q).PreservesZeroMorphisms := inferInstance
  have hc := CokernelCofork.mapIsColimit _ hu₀ (Scheme.Modules.pullback q)
  have h := DCAG.AlgebraicGeometry.ProjectiveBundleCohomology.pullbackDualMap_naturality q α
  let eA := DCAG.FundamentalGroup.pullbackDualSheafIso q A hA
  let eB := DCAG.FundamentalGroup.pullbackDualSheafIso q B hB
  have h' : dualMap ((Scheme.Modules.pullback q).map α) ≫
      (eA.symm ≪≫ (Scheme.Modules.pullback q).mapIso c₀).hom =
        eB.inv ≫ (Scheme.Modules.pullback q).map (dualMap α ≫ c₀.hom) := by
    have k : (Scheme.Modules.pullback q).map (dualMap α) ≫ eA.hom =
      eB.hom ≫ dualMap ((Scheme.Modules.pullback q).map α) := h
    rw [Functor.map_comp, Iso.eq_inv_comp, ← Category.assoc, ← k]
    simp
  exact ⟨_, ⟨isCokernelEpiComp hc eB.inv h'⟩⟩

/-- The pullback of the dual of a morphism of finite locally free modules is not zero if the
pullback of the morphism is not. -/
theorem pullback_map_dualMap_ne_zero (q : X ⟶ Y) {A B : Y.Modules}
    (hA : SheafOfModules.IsFiniteLocallyFree.{u, u, u} A)
    (hB : SheafOfModules.IsFiniteLocallyFree.{u, u, u} B) (α : A ⟶ B)
    (h : (Scheme.Modules.pullback q).map α ≠ 0) :
    (Scheme.Modules.pullback q).map (dualMap α) ≠ 0 := by
  intro h₀
  have k : (Scheme.Modules.pullback q).map (dualMap α) ≫
      (DCAG.FundamentalGroup.pullbackDualSheafIso q A hA).hom =
      (DCAG.FundamentalGroup.pullbackDualSheafIso q B hB).hom ≫
        dualMap ((Scheme.Modules.pullback q).map α) :=
    DCAG.AlgebraicGeometry.ProjectiveBundleCohomology.pullbackDualMap_naturality q α
  rw [h₀, zero_comp] at k
  exact dualMap_pullback_ne_zero q hB α h ((Preadditive.IsIso.comp_left_eq_zero _ _).mp k.symm)

/-- Under the identification of a finite locally free module with its double dual, a cokernel of a
morphism is a cokernel of its double dual. -/
theorem exists_isColimit_dualMap_dualMap {F E C : X.Modules}
    (hF : SheafOfModules.IsFiniteLocallyFree.{u, u, u} F)
    (hE : SheafOfModules.IsFiniteLocallyFree.{u, u, u} E) (θ : F ⟶ E) (u : E ⟶ C) (w : θ ≫ u = 0)
    (hu : IsColimit (CokernelCofork.ofπ u w)) :
    ∃ (i : dualSheaf (dualSheaf E) ≅ E) (w' : (dualMap (dualMap θ) ≫ i.hom) ≫ u = 0),
      Nonempty (IsColimit (CokernelCofork.ofπ u w')) := by
  have := isIso_toDoubleDual_of_isFiniteLocallyFree F
  have := isIso_toDoubleDual_of_isFiniteLocallyFree E
  have h : dualMap (dualMap θ) ≫ inv (toDoubleDual E) = inv (toDoubleDual F) ≫ θ := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← doubleDualMap, ← toDoubleDual_naturality]
    simp
  exact ⟨(asIso (toDoubleDual E)).symm, by
    rw [Iso.symm_hom, asIso_inv, h, Category.assoc, w, comp_zero],
    ⟨isCokernelEpiComp hu (inv (toDoubleDual F)) h⟩⟩

end AlgebraicGeometry.Scheme.Modules
