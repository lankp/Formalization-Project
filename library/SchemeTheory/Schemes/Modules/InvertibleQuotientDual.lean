/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerShortExactIso
public import SchemeTheory.CohomologyOfSchemes.CurveDegreeDeterminant
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleSplitting.KernelConstantRank
public import SchemeTheory.Divisors.InvertibleMorphismDivisor
public import SchemeTheory.PropertiesOfSchemes.DualShortExact
public import SchemeTheory.PropertiesOfSchemes.InvertibleRankOneScheme.Basic

/-!
# The kernel of an invertible quotient of a module of rank two

## Main results

* `AlgebraicGeometry.Scheme.Modules.nonempty_exteriorPower_two_iso`: the determinant of an extension
  of two invertible modules.
* `AlgebraicGeometry.Scheme.Modules.exists_dual_kernel`: the cokernel of the dual of a morphism with
  values in the kernel of an invertible quotient.
-/

public noncomputable section

open DCAG CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open DCAG.AlgebraicGeometry.ReflexiveModules

universe u

namespace AlgebraicGeometry.Scheme.Modules

attribute [local instance] schemeModulesMonoidal schemeModulesSymmetric

variable {X : Scheme.{u}}

/-- The determinant of an extension of two invertible modules is their tensor product. -/
theorem nonempty_exteriorPower_two_iso {K E L : X.Modules} (j : K ⟶ E) (v : E ⟶ L)
    (w : j ≫ v = 0) (h : (ShortComplex.mk j v w).ShortExact)
    (hK : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} K 1)
    (hL : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} L 1) :
    Nonempty (K ⊗ L ≅ exteriorPower E 2) := by
  have hj : Mono j := h.mono_f
  have hv : Epi v := h.epi_g
  let A (M : X.Modules) := _root_.SheafOfModules.algebras (Opens.grothendieckTopology X) M
  let d := @DCAG.SheafOfModules.TopWedge.detComparison _ _ _ _ _ (A K) (A E) (A L) j v w h.exact
    hv 1 0 hK
  have : IsIso d := @DCAG.SheafOfModules.TopWedge.isIso_detComparison _ _ _ _ _ (A K) (A E) (A L)
    j v w h.exact hj hv 1 0 hK hL
  exact ⟨((exteriorPowerOneIsoSelf K).symm ⊗ᵢ (exteriorPowerOneIsoSelf L).symm) ≪≫
    @asIso _ _ _ _ d this⟩

/-- **The dual of a morphism through the kernel of an invertible quotient.**  Let $E$ be finite
locally free of rank two, $v \colon E \to L$ an invertible quotient and $\theta \colon F \to E$ a
morphism with $v\theta = 0$ and $\theta^\vee \neq 0$.  The kernel $K$ of $v$ is invertible with
$K \otimes L \cong \det E$, and every cokernel $u$ of $\theta^\vee$ is the cokernel of a nonzero
morphism from $K^\vee$. -/
theorem exists_dual_kernel {F E L G Q : X.Modules} (θ : F ⟶ E) (v : E ⟶ L) [Epi v]
    (hθ : θ ≫ v = 0) [hE : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E 2]
    [hL : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (c : dualSheaf F ≅ G) (u : G ⟶ Q) [Epi u] (w : (dualMap θ ≫ c.hom) ≫ u = 0)
    (hu : IsColimit (CokernelCofork.ofπ u w)) (h₀ : dualMap θ ≠ 0) :
    ∃ (K : X.Modules) (_ : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property K)
      (_ : Nonempty (K ⊗ L ≅ exteriorPower E 2)) (t : dualSheaf K ⟶ G) (w' : t ≫ u = 0),
      t ≠ 0 ∧ Nonempty (IsColimit (CokernelCofork.ofπ u w')) := by
  have hK : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (kernel v) 1 :=
    DCAG.ProjectiveBundleSplitting.isFiniteLocallyFreeOfRank_kernel_of_epi_isInvertible_pred
      v inferInstance hL 1 hE
  have hL₁ : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} L 1 :=
    (DCAG.InvertibleRankOneScheme.stacksIsInvertible_iff_isFiniteLocallyFreeOfRank_one X L).mp
      ((DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr hL)
  have hs : (ShortComplex.mk (kernel.ι v) v (kernel.condition v)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel v) }
  have hd : dualMap θ = dualMap (kernel.ι v) ≫ dualMap (kernel.lift v θ hθ) := by
    rw [← dualMap_comp, kernel.lift_ι]
  have hf {M : X.Modules} {r : ℕ} (h : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M r) :=
    @DCAG.InvertibleLocallyFree.finiteLocallyFree_isFiniteLocallyFree_of_isFiniteLocallyFreeOfRank
      _ _ _ _ _ _ _ _ _ h
  have he : Epi (dualMap (kernel.ι v)) :=
    epi_dualMap_of_shortExact _ v _ inferInstance inferInstance hs.exact
      (hf hK) (hf hE) (hf hL₁)
  have hd' : dualMap (kernel.ι v) ≫ dualMap (kernel.lift v θ hθ) ≫ c.hom = dualMap θ ≫ c.hom := by
    rw [hd, Category.assoc]
  refine ⟨kernel v, (DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp
    ((DCAG.InvertibleRankOneScheme.stacksIsInvertible_iff_isFiniteLocallyFreeOfRank_one
      X _).mpr hK), nonempty_exteriorPower_two_iso _ v _ hs hK hL₁,
    dualMap (kernel.lift v θ hθ) ≫ c.hom, ?_, fun h ↦ h₀ ?_, ⟨?_⟩⟩
  · rw [← cancel_epi (dualMap (kernel.ι v)), ← Category.assoc, hd', w, comp_zero]
  · rw [hd, (cancel_mono c.hom).1 (h.trans zero_comp.symm), comp_zero]
  · refine CokernelCofork.IsColimit.ofπ' _ _ fun {A} k hk ↦ ?_
    have := CokernelCofork.IsColimit.desc' hu k (by rw [← hd', Category.assoc, hk, comp_zero])
    exact ⟨this.1, this.2⟩

end AlgebraicGeometry.Scheme.Modules
