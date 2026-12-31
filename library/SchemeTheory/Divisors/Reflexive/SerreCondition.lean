/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import SchemeTheory.CohomologyOfSchemes.Coherent.Depth
public import SchemeTheory.Divisors.Reflexive.DoubleDual

import Preliminaries.CommutativeAlgebra.UnitsNormalProper.Hartogs
import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomSlice
import Preliminaries.SheavesOfModules.ProperMapping.CoherenceClosure
import SchemeTheory.CohomologyOfSchemes.Coherent.CohenMacaulayRegular
import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
import SchemeTheory.Divisors.AssociatedPoints.Depth
import SchemeTheory.Divisors.ReflexiveStalk.Basic

/-!
# Reflexive modules and the condition `(S₂)`

A coherent module on a normal integral locally Noetherian scheme that satisfies `(S₂)` and is
supported everywhere is reflexive.

## Main results

* `IsDiscreteValuationRing.free_of_depth_ne_zero`: a finite module of nonzero depth over a discrete
  valuation ring is free.
* `DCAG.AlgebraicGeometry.ReflexiveModules.isCoherent_dualSheaf`: the dual of a coherent module on a
  locally Noetherian scheme is coherent.
* `DCAG.AlgebraicGeometry.ReflexiveModules.isReflexive_of_sheafHasPropertySk_two`: a coherent module
  with `(S₂)` and full support is reflexive.

## References

* [GW23] U. Görtz, T. Wedhorn, *Algebraic Geometry II: Cohomology of Schemes*, Proposition G.18.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 01Y2, 0AVB.

## Tags

reflexive module, Serre's condition, normal scheme
-/

public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open DCAG.SheafOfModules.SheafHomStalk

universe u

/-- A finite module of nonzero depth over a discrete valuation ring is free. -/
theorem IsDiscreteValuationRing.free_of_depth_ne_zero {A M : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [AddCommGroup M] [Module A M] [Module.Finite A M]
    (h : Module.depth A (IsLocalRing.maximalIdeal A) M ≠ 0) : Module.Free A M := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨x, hx, hreg⟩ := DCAG.Depth.ModNonzerodivisor.exists_mem_isSMulRegular_of_depth_ne_zero _ h
  rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton'] at hx
  obtain ⟨c, rfl⟩ := hx
  have hϖreg : IsSMulRegular M ϖ := hreg.of_mul
  refine Module.free_iff_isTorsionFree.mpr ⟨fun a ha ↦ ?_⟩
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha.ne_zero hϖ
  exact (u.isUnit.isSMulRegular M).mul (hϖreg.pow n)

namespace DCAG.AlgebraicGeometry.ReflexiveModules

variable {X : Scheme.{u}}

/-- **[Stacks, Tag 01Y2]** for the dual: the dual of a coherent module on a locally Noetherian
scheme is coherent. -/
theorem isCoherent_dualSheaf [IsLocallyNoetherian X] (F : X.Modules) [hF : F.IsCoherent] :
    (dualSheaf F).IsCoherent := by
  have : F.IsFinitePresentation := isFinitePresentation_of_isCoherent F
  exact ProperMapping.isCoherent_of_stacks
      (@DCAG.SheafOfModules.sheafHom_isCoherent X.carrier X.presheaf
        X.ringCatSheaf.property F (SheafOfModules.unit X.ringCatSheaf)
        ‹_› (ProperMapping.stacksIsCoherent CoherentOfFiniteType.isCoherent_unit))

/-- A coherent module that satisfies `(S₂)` and is supported everywhere has depth at least two at
the points of codimension at least two, and at least one at the points of codimension one. -/
private theorem min_two_coheight_le_depth (F : X.Modules) [F.IsCoherent]
    (hF : SheafHasPropertySk X F 2) (hsupp : _root_.SheafOfModules.supp F = Set.univ) (x : X) :
    min (2 : ℕ∞) (Order.coheight x) ≤ Module.depth (X.presheaf.stalk x)
      (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) (F.presheaf.stalk x) := by
  have : F.IsQuasicoherent := (CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent F).1
  have h : (Order.coheight x : WithBot ℕ∞) =
      Module.supportDim (X.presheaf.stalk x) (F.presheaf.stalk x) := by
    rw [Module.supportDim, support_stalk_eq_univ_of_supp_eq_univ F hsupp x,
      Order.krullDim_eq_of_orderIso OrderIso.Set.univ]
    exact (ringKrullDim_stalk_eq_coheight x).symm
  exact WithBot.coe_le_coe.mp ((min_le_min_left _ h.le).trans (hF x))

/-- On a normal integral locally Noetherian scheme the stalk of a coherent module at a point of
codimension at most one is free, if it has nonzero depth when the codimension is one. -/
private theorem free_stalk_of_coheight_le_one [IsLocallyNoetherian X] [IsIntegral X] [IsNormal X]
    (F : X.Modules) {x : X} [Module.Finite (X.presheaf.stalk x) (F.presheaf.stalk x)]
    (hx : Order.coheight x ≤ 1)
    (hdepth : min (2 : ℕ∞) (Order.coheight x) ≤ Module.depth (X.presheaf.stalk x)
      (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) (F.presheaf.stalk x)) :
    Module.Free (X.presheaf.stalk x) (F.presheaf.stalk x) := by
  obtain h | h := Order.le_one_iff.mp hx
  · have : Ring.KrullDimLE 0 (X.presheaf.stalk x) := by
      rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, h]
      rfl
    let := (Ring.KrullDimLE.isField_of_isDomain (R := X.presheaf.stalk x)).toField
    exact Module.Free.of_divisionRing (X.presheaf.stalk x) _
  · have := UnitsNormalProper.isDiscreteValuationRing_stalk h
    refine IsDiscreteValuationRing.free_of_depth_ne_zero (A := X.presheaf.stalk x) fun h0 ↦ ?_
    rw [h0, h] at hdepth
    exact absurd hdepth (by simp)

/-- The associated points of the dual of a module on an integral scheme have codimension zero. -/
private theorem notMem_associatedPoints_dualSheaf [IsIntegral X] (F : X.Modules)
    [F.IsFinitePresentation] {x : X} (hx : Order.coheight x ≠ 0) :
    x ∉ DCAG.Divisors.associatedPoints (dualSheaf F) := by
  rintro ⟨-, m, hm⟩
  have hbot : IsLocalRing.maximalIdeal (X.presheaf.stalk x) ≠ ⊥ := fun h ↦ hx <| by
    have := ringKrullDim_eq_zero_of_isField (IsLocalRing.isField_iff_maximalIdeal_eq.mpr h)
    rw [ringKrullDim_stalk_eq_coheight] at this
    exact_mod_cast this
  obtain ⟨a, ha, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hann (b : X.presheaf.stalk x) : b ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ↔
      b • m = 0 := by
    rw [← hm, Submodule.colon_span, Submodule.mem_colon_singleton, Submodule.mem_bot]
  have : IsDomain (ringStalk X.sheaf x) := inferInstanceAs (IsDomain (X.presheaf.stalk x))
  have key (b : ringStalk X.sheaf x) (n : modStalk (dualSheaf F) x) (hb : b ≠ 0)
      (h : b • n = 0) : n = 0 := by
    refine (dualModStalkEquiv F x).map_eq_zero_iff.mp (LinearMap.ext fun y ↦ ?_)
    have h1 : b • dualModStalkEquiv F x n = 0 := by rw [← map_smul, h, map_zero]
    exact (mul_eq_zero.mp (LinearMap.congr_fun h1 y)).resolve_left hb
  have h1 : m = 0 := key a m h0 ((hann a).mp ha)
  exact (Ideal.ne_top_iff_one _).mp (IsLocalRing.maximalIdeal.isMaximal _).ne_top
    ((hann 1).mpr ((one_smul _ m).trans h1))

/-- **[GW23, Proposition G.18] for sheaves.**  Let `F` be a coherent module on a normal integral
locally Noetherian scheme that satisfies `(S₂)` and is supported everywhere.  Then `F` is
reflexive. -/
theorem isReflexive_of_sheafHasPropertySk_two [IsLocallyNoetherian X] [IsIntegral X] [IsNormal X]
    (F : X.Modules) [F.IsCoherent] (hF : SheafHasPropertySk X F 2)
    (hsupp : _root_.SheafOfModules.supp F = Set.univ) : IsReflexive F := by
  have : F.IsFinitePresentation := isFinitePresentation_of_isCoherent F
  have := isCoherent_dualSheaf F
  have := isCoherent_dualSheaf (dualSheaf F)
  have : (dualSheaf F).IsFinitePresentation := isFinitePresentation_of_isCoherent _
  obtain ⟨_, _⟩ := CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent F
  have : (dualSheaf (dualSheaf F)).IsQuasicoherent :=
    (CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).1
  refine isIso_of_stalk_isIso_or_depth_two_and_not_associated (toDoubleDual F) fun x ↦ ?_
  by_cases hx : Order.coheight x ≤ 1
  · have h1 : Module.Finite (X.presheaf.stalk x) (F.presheaf.stalk x) :=
      _root_.SheafOfModules.finite_stalk X.sheaf F x
    have h2 := free_stalk_of_coheight_le_one F hx (min_two_coheight_le_depth F hF hsupp x)
    have : Module.Free (ringStalk X.sheaf x) (modStalk F x) := h2
    have : Module.Finite (ringStalk X.sheaf x) (modStalk F x) := h1
    refine .inl ((ConcreteCategory.isIso_iff_bijective _).mpr ?_)
    have := (bijective_stalkHom_toDoubleDual_iff F x).mpr inferInstance
    exact (funext (stalkFunctor_map_apply (toDoubleDual F) x)) ▸ this
  · have h2 : (2 : ℕ∞) ≤ Order.coheight x := Order.add_one_le_of_lt (lt_of_not_ge hx)
    exact .inr ⟨(le_min le_rfl h2).trans (min_two_coheight_le_depth F hF hsupp x),
      notMem_associatedPoints_dualSheaf _ fun h ↦ hx (h ▸ zero_le_one)⟩

end DCAG.AlgebraicGeometry.ReflexiveModules
