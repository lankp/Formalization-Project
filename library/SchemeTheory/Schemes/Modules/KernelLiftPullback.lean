/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.EpiGlue
public import SchemeTheory.Divisors.ProjectiveBundle.TautologicalRankTwo
public import SchemeTheory.MorphismsOfSchemes.Thickenings.ConormalRankBaseChange
public import SchemeTheory.Schemes.Modules.InvertibleQuotientDual

/-!
# Pullback of the kernel of an invertible quotient

Let $E$ be a finite locally free module of rank two on a scheme $X$ and $v \colon E \to L$ an
invertible quotient. The kernel of $v$ is invertible, and its inclusion stays injective after every
pullback. So a morphism $N \to E$ that $v$ maps to zero has the same zeros as the morphism to
$\ker v$ that it gives.

## Main results

* `AlgebraicGeometry.Scheme.Modules.mono_pullback_map_kernel_ι`
* `AlgebraicGeometry.Scheme.Modules.pullback_map_kernel_lift_eq_zero_iff`
-/

public noncomputable section

open DCAG CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open DCAG.AlgebraicGeometry.ReflexiveModules

universe u

namespace AlgebraicGeometry.Scheme.Modules

attribute [local instance] schemeModulesMonoidal schemeModulesSymmetric

variable {X : Scheme.{u}} {E L : X.Modules} (v : E ⟶ L) [Epi v]
  [hE : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E 2]
  [hL : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]

include hE hL

/-- The kernel of an invertible quotient of a module of rank two is invertible. -/
theorem isInvertible_kernel :
    SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property (kernel v) :=
  (DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp
    ((DCAG.InvertibleRankOneScheme.stacksIsInvertible_iff_isFiniteLocallyFreeOfRank_one X _).mpr
      (DCAG.ProjectiveBundleSplitting.isFiniteLocallyFreeOfRank_kernel_of_epi_isInvertible_pred
        v inferInstance hL 1 hE))

/-- The determinant is the tensor product of the kernel and the quotient. -/
theorem nonempty_kernel_tensor_iso_exteriorPower_two :
    Nonempty (kernel v ⊗ L ≅ exteriorPower E 2) :=
  nonempty_exteriorPower_two_iso _ v (kernel.condition v)
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel v) }
    (DCAG.ProjectiveBundleSplitting.isFiniteLocallyFreeOfRank_kernel_of_epi_isInvertible_pred
      v inferInstance hL 1 hE)
    ((DCAG.InvertibleRankOneScheme.stacksIsInvertible_iff_isFiniteLocallyFreeOfRank_one X L).mp
      ((DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr hL))

/-- The inclusion of the kernel of an invertible quotient stays injective after pullback. -/
theorem mono_pullback_map_kernel_ι {T : Scheme.{u}} (f : T ⟶ X) :
    Mono ((Scheme.Modules.pullback f).map (kernel.ι v)) := by
  have hE' := isFiniteLocallyFreeOfRank_pullback_obj f E 2 hE
  have hL' : SheafOfModules.IsInvertible T.sheaf.obj T.ringCatSheaf.property
      ((Scheme.Modules.pullback f).obj L) := DCAG.RelativeProj.isInvertible_pullback_obj f L hL
  have hK := DCAG.RelativeProj.isInvertible_pullback_obj f _ (isInvertible_kernel v)
  have hK' := isInvertible_kernel ((Scheme.Modules.pullback f).map v)
  have w :
      (Scheme.Modules.pullback f).map (kernel.ι v) ≫ (Scheme.Modules.pullback f).map v = 0 := by
    rw [← Functor.map_comp, kernel.condition, Functor.map_zero]
  have hs : (ShortComplex.mk _ _ (kernel.condition v)).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel v)
  have hs' : (ShortComplex.mk _ _ w).Exact := ShortComplex.exact_of_g_is_cokernel _
    (CokernelCofork.mapIsColimit _ hs.gIsCokernel (Scheme.Modules.pullback f))
  have : Epi (kernel.lift _ _ w) := hs'.epi_kernelLift
  have := DCAG.Chow.GenuineChern.isIso_of_epi_of_isInvertible (kernel.lift _ _ w) hK hK'
  exact kernel.lift_ι _ _ w ▸ mono_comp _ _

/-- **Zeros of a morphism to the kernel of an invertible quotient.**  A morphism $s \colon N \to E$
with $vs = 0$ and the morphism to $\ker v$ that it gives are zero after the same pullbacks. -/
theorem pullback_map_kernel_lift_eq_zero_iff {N : X.Modules} (s : N ⟶ E) (hs : s ≫ v = 0)
    {T : Scheme.{u}} (f : T ⟶ X) : (Scheme.Modules.pullback f).map (kernel.lift v s hs) = 0 ↔
      (Scheme.Modules.pullback f).map s = 0 := by
  have := mono_pullback_map_kernel_ι v f
  conv_rhs => rw [← kernel.lift_ι v s hs, Functor.map_comp, comp_eq_zero_iff_of_mono]

end AlgebraicGeometry.Scheme.Modules
