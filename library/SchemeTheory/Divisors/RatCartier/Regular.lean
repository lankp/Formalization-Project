/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import SchemeTheory.PropertiesOfSchemes.Serre
import Preliminaries.DerivedCategories.Resolution.Syzygies
import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
import Preliminaries.CommutativeAlgebra.Flat.SyzygyFreeLocus
import Preliminaries.MoreOnAlgebra.Grothendieck.Determinant
import Preliminaries.MoreOnAlgebra.Grothendieck.PerfectComplex
import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import SchemeTheory.Divisors.RatCartier.Defs
public import SchemeTheory.PropertiesOfSchemes.Regular
import Preliminaries.MoreOnAlgebra.RegularLocalRing.UniqueFactorization
import SchemeTheory.Divisors.GenericFunctions.Sections
import SchemeTheory.Divisors.GenericFunctions.Units
import SchemeTheory.Divisors.RatCartier.LocalEquation
import SchemeTheory.Divisors.WeilDivisor.Basic
import SchemeTheory.MorphismsOfSchemes.RegularCodimensionOne
import SchemeTheory.PropertiesOfSchemes.NormalStalkDvr
import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
import SchemeTheory.Schemes.Points.StalkSpecialization

/-!
# Divisors on regular schemes are Cartier

On a normal locally Noetherian scheme every Weil divisor is, near a point whose local ring is a
unique factorization domain, the divisor of a rational function.  Regular local rings are unique
factorization domains, hence every `ℚ`-divisor on a regular Noetherian scheme is `ℚ`-Cartier.

## Main results

* `AlgebraicGeometry.AlgebraicCycle.finite_support_of_compactSpace`: a divisor on a quasi-compact
  scheme has only finitely many nonzero coefficients.
* `AlgebraicGeometry.Scheme.orderAt_eq_one_and_eq_zero_of_comap_eq_span`: the orders of a generator
  of the prime ideal of a prime divisor.
* `AlgebraicGeometry.AlgebraicCycle.IsWeilDivisor.exists_isLocalEquation_one`: a Weil divisor is
  locally principal at the points whose local ring is a unique factorization domain.
* `AlgebraicGeometry.isRatCartier_of_isRegular`: the statement for regular schemes.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.2 and Lemma
  9.27.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 0AG0, 0AGA and 0BE9.
-/

public section

open CategoryTheory TopologicalSpace Order IsLocalRing

universe u

namespace AlgebraicGeometry

variable {Y : Scheme.{u}}

/-- A divisor on a quasi-compact scheme has only finitely many nonzero coefficients. -/
theorem AlgebraicCycle.finite_support_of_compactSpace [CompactSpace Y] {R : Type*} [Zero R]
    (D : AlgebraicCycle Y R) : D.support.Finite :=
  Set.finite_coe_iff.1 (Set.finite_univ_iff.1
    (D.locallyFiniteSupport.locallyFinite_support.finite_of_compact
      fun _ ↦ Set.singleton_nonempty _))

/-- The prime ideal of the local ring at `x` which belongs to a point `t` specializing to `x`. -/
private noncomputable def specializationPrime {t x : Y} (h : t ⤳ x) :
    PrimeSpectrum (Y.presheaf.stalk x) :=
  PrimeSpectrum.comap (Y.presheaf.stalkSpecializes h).hom (closedPoint (Y.presheaf.stalk t))

private theorem fromSpecStalk_specializationPrime {t x : Y} (h : t ⤳ x) :
    Y.fromSpecStalk x (specializationPrime h) = t := by
  have := congr($(Scheme.SpecMap_stalkSpecializes_fromSpecStalk h) (closedPoint _))
  rw [Scheme.fromSpecStalk_closedPoint] at this
  exact this

private theorem specializes_of_specializationPrime_le {t t' x : Y} (h : t ⤳ x) (h' : t' ⤳ x)
    (hle : (specializationPrime h).asIdeal ≤ (specializationPrime h').asIdeal) : t ⤳ t' := by
  rw [← fromSpecStalk_specializationPrime h, ← fromSpecStalk_specializationPrime h']
  exact ((PrimeSpectrum.le_iff_specializes _ _).1 hle).map (Y.fromSpecStalk x).continuous

section LocallyNoetherian

variable [IsNormal Y] [IsLocallyNoetherian Y]

/-- A generator of the prime ideal of a point `t` of codimension one, in the local ring at a point
`x`, is a uniformizer at `t`. -/
private theorem irreducible_stalkSpecializes_of_comap_eq_span {t x : Y} (h : t ⤳ x)
    (ht : coheight t = 1) {π : Y.presheaf.stalk x} (hπ : (maximalIdeal (Y.presheaf.stalk t)).comap
      (Y.presheaf.stalkSpecializes h).hom = Ideal.span {π}) :
    Irreducible (Y.presheaf.stalkSpecializes h π) := by
  let : Algebra (Y.presheaf.stalk x) (Y.presheaf.stalk t) :=
    (Y.presheaf.stalkSpecializes h).hom.toAlgebra
  let P := (specializationPrime h).asIdeal
  have : IsLocalization.AtPrime (Y.presheaf.stalk t) P :=
    DCAG.StalkSpecialization.isLocalization_atPrime_stalkSpecializes h
  have := isDiscreteValuationRing_stalk_of_coheight_eq_one ht
  refine (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 ?_
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P (Y.presheaf.stalk t),
    show P = Ideal.span {π} from hπ, Ideal.map_span, Set.image_singleton]
  rfl

omit [IsLocallyNoetherian Y] in
/-- If the local ring at `x` is a unique factorization domain, then the prime ideal of a point `t`
of codimension one is principal. -/
private theorem exists_generator_specializationPrime {t x : Y}
    [UniqueFactorizationMonoid (Y.presheaf.stalk x)] (h : t ⤳ x) (ht : coheight t = 1) :
    ∃ π : Y.presheaf.stalk x, (maximalIdeal (Y.presheaf.stalk t)).comap
      (Y.presheaf.stalkSpecializes h).hom = Ideal.span {π} := by
  let : Algebra (Y.presheaf.stalk x) (Y.presheaf.stalk t) :=
    (Y.presheaf.stalkSpecializes h).hom.toAlgebra
  let P := (specializationPrime h).asIdeal
  have : IsLocalization.AtPrime (Y.presheaf.stalk t) P :=
    DCAG.StalkSpecialization.isLocalization_atPrime_stalkSpecializes h
  have hP : P.height = 1 := by
    have := IsLocalization.AtPrime.ringKrullDim_eq_height P (Y.presheaf.stalk t)
    rw [ringKrullDim_stalk_eq_coheight, ht] at this
    exact_mod_cast this.symm
  exact (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hP).principal

/-- **The orders of a generator of the prime ideal of a prime divisor.**  Let `t` be a point of
codimension one which specializes to `x`, and let `π` generate the prime ideal of `t` in the local
ring at `x`.  A rational function which comes from `π` has order one at `t`, and order zero at the
other points which specialize to `x`. -/
theorem Scheme.orderAt_eq_one_and_eq_zero_of_comap_eq_span {t x : Y} (h : t ⤳ x)
    (ht : coheight t = 1) {π : Y.presheaf.stalk x} (hπ : (maximalIdeal (Y.presheaf.stalk t)).comap
      (Y.presheaf.stalkSpecializes h).hom = Ideal.span {π}) {ψ : Y.GenericFunctions}
    (hψ : ψ (Y.componentGenericPoint x) =
      Y.presheaf.stalkSpecializes (Y.componentGenericPoint_specializes x) π) :
    Y.orderAt ψ t = 1 ∧ ∀ t' : Y, t' ⤳ x → t' ≠ t → Y.orderAt ψ t' = 0 := by
  have hηt {t' : Y} (h' : t' ⤳ x) : (Y.componentGenericPoint x : Y) ⤳ t' :=
    Scheme.eq_componentGenericPoint ((Y.componentGenericPoint_specializes t').trans h') ▸
      Y.componentGenericPoint_specializes t'
  have hval {t' : Y} (h' : t' ⤳ x) : Y.presheaf.stalkSpecializes (hηt h')
      (Y.presheaf.stalkSpecializes h' π) = ψ (Y.componentGenericPoint x) :=
    (TopCat.Presheaf.stalkSpecializes_comp_apply _ _ _ _).trans hψ.symm
  refine ⟨Scheme.orderAt_eq_one_of_irreducible (hηt h) ht
    (irreducible_stalkSpecializes_of_comap_eq_span h ht hπ) (hval h), fun t' h' hne ↦ ?_⟩
  by_cases ht' : coheight t' = 1
  swap
  · exact Scheme.orderAt_of_coheight_ne_one _ ht'
  refine Scheme.orderAt_eq_zero_of_isUnit_of_specializes (hηt h') ?_ (hval h')
  by_contra hu
  refine hne (eq_of_specializes_of_coheight_le_one
    (specializes_of_specializationPrime_le h h' ?_) ht.ge ht'.le).symm
  rw [show (specializationPrime h).asIdeal = _ from hπ, Ideal.span_singleton_le_iff_mem]
  exact (mem_maximalIdeal _).2 hu

/-- The prime divisor with generic point `t` has a local equation at `x`. -/
private theorem exists_units_orderAt_eq {t x : Y} [UniqueFactorizationMonoid (Y.presheaf.stalk x)]
    (h : t ⤳ x) (ht : coheight t = 1) : ∃ ψ : Y.GenericFunctionsˣ, Y.orderAt ψ t = 1 ∧
      ∀ t' : Y, t' ⤳ x → t' ≠ t → Y.orderAt ψ t' = 0 := by
  obtain ⟨π, hπ⟩ := exists_generator_specializationPrime h ht
  obtain ⟨ψ, hψ⟩ := Scheme.exists_units_apply_eq (Y.componentGenericPoint x)
    (a := Y.presheaf.stalkSpecializes (Y.componentGenericPoint_specializes x) π)
      ((map_ne_zero_iff _ (Scheme.injective_stalkSpecializes_of_mem_genericPoints
        (Subtype.prop _) _)).2 fun h₀ ↦
          (irreducible_stalkSpecializes_of_comap_eq_span h ht hπ).ne_zero (h₀ ▸ map_zero _))
  exact ⟨ψ, Scheme.orderAt_eq_one_and_eq_zero_of_comap_eq_span h ht hπ hψ⟩

/-- A Weil divisor has a local equation at `x`, tested at the points which specialize to `x`. -/
private theorem exists_units_forall_orderAt_eq {x : Y}
    [UniqueFactorizationMonoid (Y.presheaf.stalk x)] {D : AlgebraicCycle Y ℤ}
    (hD : D.IsWeilDivisor) : ∃ ψ : Y.GenericFunctionsˣ, ∀ t : Y, t ⤳ x → Y.orderAt ψ t = D t := by
  classical
  obtain ⟨W, hW, hfin⟩ := D.supportLocallyFiniteWithinDomain' x trivial
  have hF : {t | t ⤳ x ∧ D t ≠ 0}.Finite :=
    hfin.subset fun t ht ↦ ⟨mem_of_mem_nhds (ht.1 hW), ht.2⟩
  choose! ψ h₁ h₂ using fun t (ht : t ⤳ x ∧ D t ≠ 0) ↦ exists_units_orderAt_eq ht.1 (hD ht.2)
  refine ⟨∏ t ∈ hF.toFinset, ψ t ^ D t, fun t ht ↦ Multiplicative.ofAdd.injective ?_⟩
  rw [← Scheme.orderAtHom_apply, map_prod, Finset.prod_eq_single t]
  · rw [Scheme.orderAtHom_apply, Scheme.orderAt_units_zpow]
    by_cases h : D t = 0
    · rw [h, zero_mul]
    · rw [h₁ t ⟨ht, h⟩, mul_one]
  · intro s hs hst
    rw [Scheme.orderAtHom_apply, Scheme.orderAt_units_zpow,
      h₂ s (hF.mem_toFinset.1 hs) t ht hst.symm, mul_zero, ofAdd_zero]
  · intro h
    have : D t = 0 := by_contra fun h' ↦ h (hF.mem_toFinset.2 ⟨ht, h'⟩)
    rw [this, zpow_zero, map_one]

/-- **A Weil divisor is locally principal** at the points whose local ring is a unique factorization
domain ([Stacks, Tag 0BE9]): near such a point `x` it is the divisor of a rational function. -/
theorem AlgebraicCycle.IsWeilDivisor.exists_isLocalEquation_one {D : AlgebraicCycle Y ℤ}
    (hD : D.IsWeilDivisor) (x : Y) [UniqueFactorizationMonoid (Y.presheaf.stalk x)] :
    ∃ (U : Y.Opens) (ψ : Y.GenericFunctions), x ∈ U ∧ IsLocalEquation D.toRat 1 U ψ := by
  obtain ⟨ψ, hψ⟩ := exists_units_forall_orderAt_eq (x := x) hD
  let E := principalCycle (ψ : Y.GenericFunctions) - D
  have hx : x ∉ E.closedSupport := by
    rw [AlgebraicCycle.mem_closedSupport_iff]
    rintro ⟨t, h, ht⟩
    exact h (sub_eq_zero.2 (hψ t ht))
  refine ⟨E.closedSupport.compl, ψ, hx, Scheme.isUnit_iff_forall_ne_zero.1 ψ.isUnit, ?_⟩
  intro y hy
  have : E y = 0 := by
    by_contra h
    exact hy (AlgebraicCycle.mem_closedSupport_iff.2 ⟨y, h, specializes_rfl⟩)
  have h : Y.orderAt ψ y = D y := sub_eq_zero.1 this
  simp [h]

end LocallyNoetherian

/-- **Every `ℚ`-divisor on a regular Noetherian scheme is `ℚ`-Cartier** ([Stacks, Tags 0AG0 and
0AGA]). The scheme is Noetherian so that the coefficients have a common denominator; that `Y` is
normal is AxiomMath's `AlgebraicGeometry.isNormal_of_isRegular`. -/
theorem isRatCartier_of_isRegular [IsNormal Y] [IsNoetherian Y] (hY : IsRegular Y)
    {D : AlgebraicCycle Y ℚ} (hD : D.IsWeilDivisor) : IsRatCartier D := by
  classical
  have hfin : D.support.Finite := D.finite_support_of_compactSpace
  let n : ℕ := ∏ x ∈ hfin.toFinset, (D x).den
  let E : AlgebraicCycle Y ℤ := D.mapRange (fun q ↦ ((n : ℚ) * q).num) (by simp)
  have hE (x : Y) : (E x : ℚ) = n * D x := by
    by_cases hx : D x = 0
    · simp [E, hx]
    · obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun x ↦ (D x).den) (hfin.mem_toFinset.2 hx)
      have h : (n * D x : ℚ) = (m * (D x).num : ℤ) := by
        rw [show n = (D x).den * m from hm]
        push_cast
        rw [mul_right_comm, mul_comm ((D x).den : ℚ), Rat.mul_den_eq_num, mul_comm]
      change (((n * D x : ℚ).num : ℤ) : ℚ) = _
      rw [h, Rat.num_intCast]
  refine ⟨n, Finset.prod_pos fun x _ ↦ (D x).den_pos, fun x ↦ ?_⟩
  have := (((isRegular_tfae Y).out 1 2 rfl rfl).1 hY).2 x
  have := IsRegularLocalRing.uniqueFactorizationMonoid (Y.presheaf.stalk x)
  have hE' : E.IsWeilDivisor := hD.mapRange _
  obtain ⟨U, ψ, hxU, h₁, h₂⟩ := hE'.exists_isLocalEquation_one x
  exact ⟨U, ψ, hxU, h₁, fun y hy ↦ by rw [← hE, ← h₂ y hy]; simp⟩

end AlgebraicGeometry
