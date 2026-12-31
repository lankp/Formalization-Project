/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.Meromorphic.FittingIdeals
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Mathlib.Order.KrullDimension
public import Mathlib.RingTheory.Regular.RegularSequence
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import SchemeTheory.EtaleMorphismsOfSchemes.NormalCrossings.Defs
public import SchemeTheory.MorphismsOfSchemes.RegularCodimensionOne
public import SchemeTheory.PropertiesOfSchemes.Regular
import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleBasics.NormalCrossings.Components
import SchemeTheory.PropertiesOfSchemes.Dimension

/-!
# The components of a strict normal crossings divisor

A reduced divisor on a locally Noetherian scheme is given by the set `T` of the generic points of
its components.  If it is a strict normal crossings divisor, then each component is regular and is
itself an effective Cartier divisor.

## Main results

* `AlgebraicGeometry.isRegular_subscheme_vanishingIdeal_closure`: the components are regular.
* `AlgebraicGeometry.isEffectiveCartierDivisor_vanishingIdeal_closure`: they are effective Cartier
  divisors.
* `AlgebraicGeometry.exists_isWeaklyRegular_ofList_eq_stalk_vanishingIdeal_closure_sup`: the
  intersection of two components is given by a regular sequence with two elements.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Remark 9.5 (2).
* [Stacks Project](https://stacks.math.columbia.edu), Tags 0BI9 and 0BIA.
-/

public section

open CategoryTheory Order TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)
open DCAG.Divisors (IsEffectiveCartierDivisor IsStrictNormalCrossingsDivisor)

universe u

namespace AlgebraicGeometry

variable {Y : Scheme.{u}}

/-- Let `Z` be the union of the closures of the points of a set `T` of points of codimension one,
and let the reduced subscheme `Z` be a strict normal crossings divisor.  Then the closure of each
`t ∈ T` is one of the irreducible components to which AxiomMath's
`DCAG.Divisors.isStrictNormalCrossingsDivisor_iff` refers. -/
private theorem exists_componentIdeal_eq_vanishingIdeal_closure {T : Set Y}
    (hT : ∀ t ∈ T, coheight t = 1) {Z : Closeds Y} (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t})
    {t : Y} (ht : t ∈ T) : ∃ C : irreducibleComponents (vanishingIdeal Z).subscheme,
      DCAG.Divisors.componentIdeal (vanishingIdeal Z) C =
        vanishingIdeal ⟨closure {t}, isClosed_closure⟩ := by
  set D := vanishingIdeal Z
  have hr : Set.range D.subschemeι = Z := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have hZ' {y : Y} : y ∈ Set.range D.subschemeι ↔ ∃ t ∈ T, t ⤳ y := by
    simp [hr, hZ, specializes_iff_mem_closure]
  obtain ⟨s, rfl⟩ := hZ'.2 ⟨t, ht, specializes_rfl⟩
  have hs : s ∈ genericPoints D.subscheme := by
    refine (mem_genericPoints_iff_isMax _ _).2 fun b hb ↦ ?_
    have hb' := (Scheme.le_iff_specializes.1 hb).map D.subschemeι.continuous
    obtain ⟨t₁, h₁, h₁b⟩ := hZ'.1 ⟨b, rfl⟩
    obtain rfl := eq_of_specializes_of_coheight_le_one (h₁b.trans hb') (hT _ h₁).ge (hT _ ht).le
    exact (D.subschemeι.isClosedEmbedding.injective (h₁b.antisymm hb').eq.symm).le
  have hc : closure (D.subschemeι '' closure {s}) = closure {D.subschemeι s} := by
    rw [← D.subschemeι.isClosedEmbedding.closure_image_eq, closure_closure, Set.image_singleton]
  exact ⟨⟨closure {s}, hs⟩, by simp [DCAG.Divisors.componentIdeal, hc]⟩

/-- **The components of a strict normal crossings divisor are regular** ([Stacks, Tag 0BIA]).  Let
`Z` be the union of the closures of the points of a set `T` of points of codimension one, and let
the reduced subscheme `Z` be a strict normal crossings divisor.  Then the reduced subscheme on the
closure of each `t ∈ T` is regular.  By AxiomMath's
`DCAG.Divisors.isStrictNormalCrossingsDivisor_iff`. -/
theorem isRegular_subscheme_vanishingIdeal_closure [IsLocallyNoetherian Y] {T : Set Y}
    (hT : ∀ t ∈ T, coheight t = 1) {Z : Closeds Y} (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t})
    (h : IsStrictNormalCrossingsDivisor (vanishingIdeal Z)) {t : Y} (ht : t ∈ T) :
    IsRegular (vanishingIdeal ⟨closure {t}, isClosed_closure⟩).subscheme := by
  obtain ⟨C, hC⟩ := exists_componentIdeal_eq_vanishingIdeal_closure hT hZ ht
  have h' := (((DCAG.Divisors.isStrictNormalCrossingsDivisor_iff _ h.1).1 h).2.2
    {C} (Finset.singleton_nonempty _)).1
  simpa [DCAG.Divisors.componentIntersection, hC] using h'

/-- **The components of a strict normal crossings divisor are effective Cartier divisors**
([Stacks, Tag 0BIA]), in the situation of
`AlgebraicGeometry.isRegular_subscheme_vanishingIdeal_closure`. -/
theorem isEffectiveCartierDivisor_vanishingIdeal_closure [IsLocallyNoetherian Y] {T : Set Y}
    (hT : ∀ t ∈ T, coheight t = 1) {Z : Closeds Y} (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t})
    (h : IsStrictNormalCrossingsDivisor (vanishingIdeal Z)) {t : Y} (ht : t ∈ T) :
    IsEffectiveCartierDivisor (vanishingIdeal ⟨closure {t}, isClosed_closure⟩) := by
  obtain ⟨C, hC⟩ := exists_componentIdeal_eq_vanishingIdeal_closure hT hZ ht
  exact hC ▸ ((DCAG.Divisors.isStrictNormalCrossingsDivisor_iff _ h.1).1 h).2.1 C

/-- **Two components of a strict normal crossings divisor meet transversally** ([Stacks, Tag 0BIA]),
in the situation of `AlgebraicGeometry.isRegular_subscheme_vanishingIdeal_closure`.  At a point `y`
of the intersection of the closures of two points of `T` the ideal of the intersection is generated
by a regular sequence with two elements. -/
theorem exists_isWeaklyRegular_ofList_eq_stalk_vanishingIdeal_closure_sup [IsLocallyNoetherian Y]
    {T : Set Y} (hT : ∀ t ∈ T, coheight t = 1) {Z : Closeds Y}
    (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t})
    (h : IsStrictNormalCrossingsDivisor (vanishingIdeal Z)) {t₁ t₂ : Y} (h₁ : t₁ ∈ T) (h₂ : t₂ ∈ T)
    (hne : t₁ ≠ t₂) {y : Y} (hy₁ : t₁ ⤳ y) (hy₂ : t₂ ⤳ y) :
    ∃ zs : List (Y.presheaf.stalk y), zs.length = 2 ∧
      (∀ z ∈ zs, z ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) ∧
      RingTheory.Sequence.IsWeaklyRegular (Y.presheaf.stalk y) zs ∧
      Ideal.ofList zs = IdealSheafData.stalk (vanishingIdeal ⟨closure {t₁}, isClosed_closure⟩ ⊔
        vanishingIdeal ⟨closure {t₂}, isClosed_closure⟩) y := by
  classical
  obtain ⟨C₁, hC₁⟩ := exists_componentIdeal_eq_vanishingIdeal_closure hT hZ h₁
  obtain ⟨C₂, hC₂⟩ := exists_componentIdeal_eq_vanishingIdeal_closure hT hZ h₂
  have hC : C₁ ≠ C₂ := by
    rintro rfl
    have h' := congrArg (fun I : Y.IdealSheafData ↦ (I.support : Set Y)) (hC₁.symm.trans hC₂)
    simp only [Scheme.IdealSheafData.coe_support_vanishingIdeal] at h'
    exact hne ((specializes_iff_closure_subset.2 h'.ge).antisymm
      (specializes_iff_closure_subset.2 h'.le)).eq
  have hJ : DCAG.Divisors.componentIntersection (vanishingIdeal Z) {C₁, C₂} =
      vanishingIdeal ⟨closure {t₁}, isClosed_closure⟩ ⊔
        vanishingIdeal ⟨closure {t₂}, isClosed_closure⟩ := by
    rw [DCAG.Divisors.componentIntersection, Finset.iSup_insert, Finset.iSup_singleton, hC₁, hC₂]
  obtain ⟨-, zs, hl, hm, hw, hs⟩ :=
    DCAG.Divisors.exists_isWeaklyRegular_ofList_eq_stalk_componentIntersection _ h {C₁, C₂}
      (Finset.insert_nonempty _ _) y (by
        rw [hJ, Scheme.IdealSheafData.support_sup]
        simp [← specializes_iff_mem_closure, hy₁, hy₂])
  exact ⟨zs, by rw [hl, Finset.card_pair hC], hm, hw, hs.trans (by rw [hJ])⟩

end AlgebraicGeometry
