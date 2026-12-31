/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.CohenMacaulay
public import SchemeTheory.PropertiesOfSchemes.Serre

import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.TrdegLift
import SchemeTheory.PropertiesOfSchemes.CohenMacaulayCharacterization
import SchemeTheory.PropertiesOfSchemes.Dimension
import SchemeTheory.PropertiesOfSchemes.SerreConnected

/-!
# Normality of a connected scheme along one irreducible component

Let `Z` be a connected Noetherian scheme satisfying Serre's condition `(S₂)` and `x` a point whose
local ring is a field.  Suppose that the local ring of `Z` at every specialization of `x` which has
dimension one is a discrete valuation ring.  Then `Z` is integral and normal with generic point `x`.

## Main results

* `AlgebraicGeometry.Scheme.isIntegral_and_isNormal_of_isDiscreteValuationRing`.

## References

* [Stacks] Stacks Project, Tag 031S
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

variable {Z : Scheme.{u}}

/-- If the local ring at `z` is a domain, then only one point whose local ring has dimension zero
specializes to `z`. -/
theorem eq_of_specializes_of_isDomain_stalk {x y z : Z} [IsDomain (Z.presheaf.stalk z)]
    (hx : ringKrullDim (Z.presheaf.stalk x) = 0) (hy : ringKrullDim (Z.presheaf.stalk y) = 0)
    (hxz : x ⤳ z) (hyz : y ⤳ z) : x = y := by
  have key {a : Z} (ha : ringKrullDim (Z.presheaf.stalk a) = 0) (haz : a ⤳ z) :
      Z.fromSpecStalk z (⊥ : PrimeSpectrum (Z.presheaf.stalk z)) = a := by
    obtain ⟨q, rfl⟩ := range_fromSpecStalk.ge haz
    exact eq_of_specializes_of_ringKrullDim_stalk_eq_zero
      (((PrimeSpectrum.le_iff_specializes _ _).mp bot_le).map (Z.fromSpecStalk z).continuous) ha
  exact (key hx hxz).symm.trans (key hy hyz)

/-- Let `Z` be a connected Noetherian scheme satisfying `(S₂)` and `x` a point whose local ring is a
field.  If the local ring at every specialization of `x` of codimension one is a discrete valuation
ring, then `Z` is integral and normal, and `x` is its generic point. -/
theorem isIntegral_and_isNormal_of_isDiscreteValuationRing [IsNoetherian Z] [ConnectedSpace Z]
    (hZ : HasPropertySk Z 2) {x : Z} (hx : IsField (Z.presheaf.stalk x))
    (h : ∀ z, x ⤳ z → ringKrullDim (Z.presheaf.stalk z) = 1 →
      ∃ _ : IsDomain (Z.presheaf.stalk z), IsDiscreteValuationRing (Z.presheaf.stalk z)) :
    IsIntegral Z ∧ IsNormal Z ∧ closure {x} = (Set.univ : Set Z) := by
  have hx0 : ringKrullDim (Z.presheaf.stalk x) = 0 := ringKrullDim_eq_zero_of_isField hx
  have hxS : closure {x} ∈ irreducibleComponents Z :=
    (ringKrullDim_stalk_eq_zero_iff_mem_genericPoints Z x).mp hx0
  -- the local rings of dimension at most one at the specializations of `x`
  have hreg (z : Z) (hz : x ⤳ z) (hd : ringKrullDim (Z.presheaf.stalk z) ≤ 1) :
      ∃ _ : IsDomain (Z.presheaf.stalk z), IsRegularLocalRing (Z.presheaf.stalk z) := by
    obtain hd | hd := hd.lt_or_eq
    · have h0 : ringKrullDim (Z.presheaf.stalk z) = 0 :=
        le_antisymm (ENat.WithBot.lt_add_one_iff.mp (by simpa using hd))
          ringKrullDim_nonneg_of_nontrivial
      obtain rfl := eq_of_specializes_of_ringKrullDim_stalk_eq_zero hz h0
      let := hx.toField
      exact ⟨inferInstance, inferInstance⟩
    · obtain ⟨_, _⟩ := h z hz hd
      exact ⟨inferInstance, inferInstance⟩
  have huniv : closure {x} = (Set.univ : Set Z) := by
    refine eq_univ_of_mem_irreducibleComponents hZ hxS fun z hz hd T hT hzT ↦ ?_
    obtain ⟨_, -⟩ := hreg z (specializes_iff_mem_closure.mpr hz) hd
    obtain ⟨y, hy⟩ := QuasiSober.sober hT.1 (isClosed_of_mem_irreducibleComponents T hT)
    have hy0 : ringKrullDim (Z.presheaf.stalk y) = 0 :=
      (ringKrullDim_stalk_eq_zero_iff_mem_genericPoints Z y).mpr (by
        rwa [genericPoints, Set.mem_ofPred_eq, hy.def])
    obtain rfl := eq_of_specializes_of_isDomain_stalk hy0 hx0 (hy.specializes hzT)
      (specializes_iff_mem_closure.mpr hz)
    exact hy.def.symm
  have : IsNormal Z := (isNormal_iff_hasPropertySk_two_and_isRegularInCodimension_one Z).mpr
    ⟨hZ, fun z hd ↦ (hreg z (specializes_iff_mem_closure.mpr (huniv ▸ trivial)) hd).2⟩
  have hirr : IrreducibleSpace Z :=
    (irreducibleSpace_def _).mpr (huniv.symm ▸ isIrreducible_singleton.closure :)
  exact ⟨isIntegral_of_irreducibleSpace_of_isReduced Z, this, huniv⟩

end AlgebraicGeometry.Scheme
