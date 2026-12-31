/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.InvertibleComplexes
public import SchemeTheory.DeRhamCohomology.DeRham.ExteriorPowerPullback
public import SchemeTheory.Divisors.ZeroLocus

/-!
# The class of an incidence divisor

Let $v \colon E \to L$ be an invertible quotient of a module of rank two on a scheme $P$, and
$s \colon M^\vee \to E$ a morphism with $M$ invertible. The zeros $D$ of $s$ lie in the zeros $H$ of
$v s$. If $D$ is an effective Cartier divisor on $H$, then
$\mathcal{O}_H(D) \otimes L|_H \cong M|_H \otimes \det E|_H$.

## Main results

* `DCAG.Duality.exists_factor_of_isZeroLocus`, `DCAG.Duality.isLocallyPrincipal_ker_incidence`,
  `DCAG.Duality.nonempty_divisorSheaf_incidence_iso`
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory DCAG.Divisors
open AlgebraicGeometry.Scheme.Modules
open DCAG.AlgebraicGeometry.ReflexiveModules

universe u

namespace DCAG.Duality

attribute [local instance] schemeModulesMonoidal schemeModulesSymmetric

variable {P H D : Scheme.{u}} {M E L : P.Modules}

/-- The dual of an invertible module has it as an inverse. -/
@[expose] def hasInverseDual
    (hM : SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property M) :
    HasInverse (dualSheaf M) :=
  .ofBraided (nonempty_dual_tensor M hM).some

/-- The zeros of $s$ lie in the zeros of $v s$. -/
theorem exists_factor_of_isZeroLocus {N : P.Modules} {s : N ⟶ E} {v : E ⟶ L} {ι : H ⟶ P}
    {κ : D ⟶ P} (hκ : IsZeroLocus s κ) (hι : IsZeroLocus (s ≫ v) ι) : ∃ j : D ⟶ H, j ≫ ι = κ :=
  (hι κ).1 (by rw [Functor.map_comp, (hκ κ).2 ⟨𝟙 _, Category.id_comp _⟩, zero_comp])

variable (hM : SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property M)
  (hE : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E 2)
  (hL : SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property L)
  {s : dualSheaf M ⟶ E} {v : E ⟶ L} [Epi v] {ι : H ⟶ P} [IsClosedImmersion ι] {j : D ⟶ H}
  (hj : IsZeroLocus s (j ≫ ι)) (hι : IsZeroLocus (s ≫ v) ι)

/-- The restriction of the dual of an invertible module has the restriction of the module as an
inverse. -/
def hasInversePullbackDual : HasInverse ((Scheme.Modules.pullback ι).obj (dualSheaf M)) :=
  have hM' : SheafOfModules.IsInvertible H.sheaf.obj H.ringCatSheaf.property
    ((Scheme.Modules.pullback ι).obj M) := DCAG.RelativeProj.isInvertible_pullback_obj ι M hM
  .ofBraided (whiskerRightIso (DCAG.FundamentalGroup.pullbackDualSheafIso ι M
    (DCAG.Divisors.isFiniteLocallyFree_of_isInvertible P M)) _ ≪≫ (nonempty_dual_tensor _ hM').some)

include hM hE hL hj hι

omit hM in
/-- The zeros of $s$ are the zeros of a morphism of invertible modules on the zeros of $v s$. -/
theorem exists_isZeroLocus_kernel : ∃ (K : H.Modules)
    (_ : SheafOfModules.IsInvertible H.sheaf.obj H.ringCatSheaf.property K)
    (_ : Nonempty (K ⊗ (Scheme.Modules.pullback ι).obj L ≅
      exteriorPower ((Scheme.Modules.pullback ι).obj E) 2))
    (τ : (Scheme.Modules.pullback ι).obj (dualSheaf M) ⟶ K), IsZeroLocus τ j := by
  have hE' := isFiniteLocallyFreeOfRank_pullback_obj ι E 2 hE
  have hL' : SheafOfModules.IsInvertible H.sheaf.obj H.ringCatSheaf.property
      ((Scheme.Modules.pullback ι).obj L) := DCAG.RelativeProj.isInvertible_pullback_obj ι L hL
  have h₀ : (Scheme.Modules.pullback ι).map s ≫ (Scheme.Modules.pullback ι).map v = 0 := by
    rw [← Functor.map_comp]
    exact (hι ι).2 ⟨𝟙 _, Category.id_comp _⟩
  exact ⟨_, isInvertible_kernel ((Scheme.Modules.pullback ι).map v),
    nonempty_kernel_tensor_iso_exteriorPower_two _, _, IsZeroLocus.kernel_lift
      (IsZeroLocus.of_comp hj) _ h₀⟩

/-- The zeros of $s$ are locally principal in the zeros of $v s$. -/
theorem isLocallyPrincipal_ker_incidence : IsLocallyPrincipal j.ker := by
  obtain ⟨K, hK, -, τ, hτ⟩ := exists_isZeroLocus_kernel hE hL hj hι
  exact isLocallyPrincipal_ker_of_isZeroLocus (hasInversePullbackDual hM) τ j hτ

/-- **The class of the incidence divisor**: $\mathcal{O}_H(D) \otimes L|_H \cong
M|_H \otimes \det E|_H$. -/
theorem nonempty_divisorSheaf_incidence_iso [IsEffectiveCartierDivisor j.ker] :
    Nonempty (divisorSheaf j.ker ⊗ (Scheme.Modules.pullback ι).obj L ≅
      (Scheme.Modules.pullback ι).obj M ⊗ exteriorPower ((Scheme.Modules.pullback ι).obj E) 2) := by
  obtain ⟨K, hK, ⟨e⟩, τ, hτ⟩ := exists_isZeroLocus_kernel hE hL hj hι
  obtain ⟨d⟩ := nonempty_divisorSheaf_iso_of_isZeroLocus (hasInversePullbackDual hM) τ j hτ
    inferInstance
  exact ⟨whiskerRightIso d _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ e⟩

end DCAG.Duality
