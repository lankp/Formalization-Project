/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Schemes.Modules.DualPullback
import SchemeTheory.ChowHomologyAndChernClasses.Modules.DualExactPairing

/-!
# The incidence morphism of two quotients

Let $\varphi \colon A \to B$ be a morphism of finite locally free modules on a scheme $X$, and let
$x \colon A^\vee \to L_1$ and $v \colon B \to L_2$ be quotients. The dual of $x$ is a morphism
$r \colon L_1^\vee \to A$. The zeros of $\varphi r$, of $(v\varphi)^\vee$ and of $v\varphi r$ are
those of $x\varphi^\vee$, of $v\varphi$ and of $x(v\varphi)^\vee$.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.dualQuotient`: the morphism $r$.

## Main results

* `AlgebraicGeometry.Scheme.Modules.pullback_map_dualMap_eq_zero_iff`: a morphism and its dual have
  the same zeros.
* `AlgebraicGeometry.Scheme.Modules.pullback_map_dualQuotient_comp_eq_zero_iff`
-/

public noncomputable section

open DCAG CategoryTheory Limits AlgebraicGeometry
open DCAG.AlgebraicGeometry.ReflexiveModules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {A B L₁ : X.Modules}
  (hA : SheafOfModules.IsFiniteLocallyFree.{u, u, u} A)
  (hB : SheafOfModules.IsFiniteLocallyFree.{u, u, u} B)

include hA hB in
/-- A morphism of finite locally free modules and its dual are zero after the same pullbacks. -/
theorem pullback_map_dualMap_eq_zero_iff (φ : A ⟶ B) {T : Scheme.{u}} (f : T ⟶ X) :
    (Scheme.Modules.pullback f).map (dualMap φ) = 0 ↔ (Scheme.Modules.pullback f).map φ = 0 := by
  have h : (Scheme.Modules.pullback f).map (dualMap φ) ≫
      (DCAG.FundamentalGroup.pullbackDualSheafIso f A hA).hom =
        (DCAG.FundamentalGroup.pullbackDualSheafIso f B hB).hom ≫
          dualMap ((Scheme.Modules.pullback f).map φ) :=
    DCAG.AlgebraicGeometry.ProjectiveBundleCohomology.pullbackDualMap_naturality f φ
  rw [← Preadditive.IsIso.comp_right_eq_zero _
    (DCAG.FundamentalGroup.pullbackDualSheafIso f A hA).hom, h,
    Preadditive.IsIso.comp_left_eq_zero]
  exact ⟨eq_zero_of_dualMap_eq_zero (VectorBundleKZero.isFiniteLocallyFree_pullback f _ hB) _,
    fun h ↦ h ▸ dualMap_zero⟩

/-- The morphism $L_1^\vee \to A$ given by a morphism $A^\vee \to L_1$. -/
def dualQuotient [IsIso (toDoubleDual A)] (x : dualSheaf A ⟶ L₁) : dualSheaf L₁ ⟶ A :=
  dualMap x ≫ inv (toDoubleDual A)

/-- The morphism $L_1^\vee \to A$, composed with $A \to A^{\vee\vee}$, is the dual morphism. -/
theorem dualQuotient_toDoubleDual [IsIso (toDoubleDual A)] (x : dualSheaf A ⟶ L₁) :
    dualQuotient x ≫ toDoubleDual A = dualMap x := by
  simp [dualQuotient]

/-- The composition with the morphism to the double dual. -/
theorem dualQuotient_comp_toDoubleDual [IsIso (toDoubleDual A)] (x : dualSheaf A ⟶ L₁)
    (φ : A ⟶ B) : (dualQuotient x ≫ φ) ≫ toDoubleDual B = dualMap (dualMap φ ≫ x) := by
  rw [Category.assoc, toDoubleDual_naturality, dualQuotient, Category.assoc,
    IsIso.inv_hom_id_assoc, dualMap_comp, doubleDualMap]

include hB in
/-- The morphisms $\varphi r$ and $x\varphi^\vee$ are zero after the same pullbacks. -/
theorem pullback_map_dualQuotient_comp_eq_zero_iff [IsIso (toDoubleDual A)]
    (hL : SheafOfModules.IsFiniteLocallyFree.{u, u, u} L₁) (x : dualSheaf A ⟶ L₁) (φ : A ⟶ B)
    {T : Scheme.{u}} (f : T ⟶ X) : (Scheme.Modules.pullback f).map (dualQuotient x ≫ φ) = 0 ↔
      (Scheme.Modules.pullback f).map (dualMap φ ≫ x) = 0 := by
  have := isIso_toDoubleDual_of_isFiniteLocallyFree B
  rw [← pullback_map_dualMap_eq_zero_iff (isFiniteLocallyFree_dualSheaf B hB) hL,
    ← dualQuotient_comp_toDoubleDual, Functor.map_comp _ _ (toDoubleDual B),
    Preadditive.IsIso.comp_right_eq_zero]

end AlgebraicGeometry.Scheme.Modules
