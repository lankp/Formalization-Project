/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.GenericFunctions.Units
public import SchemeTheory.Divisors.WeilDivisor.Basic
import SchemeTheory.PropertiesOfSchemes.NormalStalkDvr

/-!
# Weil divisors on the spectrum of a factorial ring

On the spectrum of a Noetherian factorial domain every Weil divisor is the divisor of a rational
function.

## Main results

* `AlgebraicGeometry.AlgebraicCycle.IsWeilDivisor.exists_principalCycle_eq_of_factorial`.

## References

* [Stacks Project, Tag 0BE9](https://stacks.math.columbia.edu/tag/0BE9)

## Tags

Weil divisor, class group, factorial ring
-/

public section

open CategoryTheory TopologicalSpace Order IsLocalRing

universe u

namespace AlgebraicGeometry

variable {R : CommRingCat.{u}} [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
  [IsNormal (Spec R)]

/-- A prime element of a prime ideal of height one generates it. -/
private theorem span_singleton_eq_of_prime_of_height_eq_one {A : Type*} [CommRing A] [IsDomain A]
    {I : Ideal A} [I.IsPrime] {π : A} (hπ : Prime π) (hπI : π ∈ I) (hI : I.height = 1) :
    Ideal.span {π} = I := by
  have : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
  have hle : Ideal.span {π} ≤ I := (Ideal.span_singleton_le_iff_mem _).2 hπI
  refine hle.eq_of_not_lt fun hlt ↦ ?_
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rw [hI] at h1
  have h2 : (Ideal.span {π}).height = 0 := by
    cases h : (Ideal.span {π}).height with
    | top => rw [h] at h1; exact absurd h1 (by decide)
    | coe n =>
      rw [h] at h1
      have : n + 1 ≤ 1 := by exact_mod_cast h1
      simp [show n = 0 by lia]
  rw [Ideal.height_eq_zero_iff_eq_bot] at h2
  exact hπ.ne_zero (Ideal.span_singleton_eq_bot.1 h2)

omit [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R] [IsNormal (Spec R)] in
/-- A generator of the prime ideal of a point generates the maximal ideal of its local ring. -/
private theorem maximalIdeal_stalk_eq_span_toStalk (t : Spec R) {π : R}
    (hspan : Ideal.span {π} = t.asIdeal) :
    letI : IsLocalRing ((Spec.structureSheaf R).presheaf.stalk t) :=
      inferInstanceAs (IsLocalRing ((Spec R).presheaf.stalk t))
    IsLocalRing.maximalIdeal ((Spec.structureSheaf R).presheaf.stalk t) =
      Ideal.span {StructureSheaf.toStalk R t π} := by
  have : t.asIdeal.IsPrime := t.isPrime
  let : IsLocalRing ((Spec.structureSheaf R).presheaf.stalk t) :=
    inferInstanceAs (IsLocalRing ((Spec R).presheaf.stalk t))
  let := StructureSheaf.stalkAlgebra R (p := (t : PrimeSpectrum R))
  have := StructureSheaf.IsLocalization.to_stalk R (p := (t : PrimeSpectrum R))
  refine (IsLocalization.AtPrime.map_eq_maximalIdeal t.asIdeal _).symm.trans ?_
  exact (congrArg (Ideal.map _) hspan.symm).trans
    ((Ideal.map_span _ _).trans (congrArg Ideal.span Set.image_singleton))

omit [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R] [IsNormal (Spec R)] in
/-- A generator of a prime divisor is invertible at every other prime divisor. -/
private theorem mem_basicOpen_of_coheight_eq_one {t t' : Spec R} (ht : coheight t = 1)
    (ht' : coheight t' = 1) (hne : t' ≠ t) {π : R} (hspan : Ideal.span {π} = t.asIdeal) :
    t' ∈ (Spec R).basicOpen ((Scheme.ΓSpecIso R).inv π) := by
  rw [basicOpen_eq_of_affine]
  refine fun hπt' ↦ hne ?_
  have : t.asIdeal.IsPrime := t.isPrime
  have : t'.asIdeal.IsPrime := t'.isPrime
  have h0 : t.asIdeal.height = 1 := by rw [idealHeight_eq_coheight R t]; exact ht
  have h1 : t'.asIdeal.height = 1 := by rw [idealHeight_eq_coheight R t']; exact ht'
  have hle : t.asIdeal ≤ t'.asIdeal :=
    hspan ▸ (Ideal.span_singleton_le_iff_mem _).2 hπt'
  refine (PrimeSpectrum.ext (hle.eq_of_not_lt fun hlt ↦ ?_)).symm
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rw [h0, h1] at h2
  exact absurd h2 (by decide)

omit [IsNoetherianRing R] [UniqueFactorizationMonoid R] in
/-- A nonzero element of `R` is a rational function on `Spec R`, with its germ at every point. -/
private theorem exists_units_stalkSpecializes_germ {s : Γ(Spec R, ⊤)} (hs0 : s ≠ 0) :
    ∃ (ψ : (Spec R).GenericFunctionsˣ) (η : genericPoints (Spec R)), ∀ x : Spec R,
      ∃ h : (η : Spec R) ⤳ x,
        (Spec R).presheaf.stalkSpecializes h ((Spec R).presheaf.germ ⊤ x trivial s) =
          (ψ : (Spec R).GenericFunctions) η := by
  let η : genericPoints (Spec R) := ⟨genericPoint _, Scheme.genericPoint_mem_genericPoints _⟩
  have ha : (Spec R).presheaf.germ ⊤ (η : Spec R) trivial s ≠ 0 :=
    (map_ne_zero_iff _ (germ_injective_of_isIntegral (Spec R) (U := ⊤) (η : Spec R) trivial)).2 hs0
  obtain ⟨ψ, hψ⟩ := Scheme.exists_units_apply_eq η ha
  have : Subsingleton (genericPoints (Spec R)) := ⟨fun a b ↦ by
    have h (c : genericPoints (Spec R)) : (c : Spec R) = genericPoint (Spec R) := by
      simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using c.2
    exact Subtype.ext ((h a).trans (h b).symm)⟩
  refine ⟨ψ, η, fun x ↦ ?_⟩
  have hx : (η : Spec R) ⤳ x := by
    have h1 : (Spec R).componentGenericPoint x = η := Subsingleton.elim _ _
    exact h1 ▸ (Spec R).componentGenericPoint_specializes x
  exact ⟨hx, hψ ▸ TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _⟩

/-- On the spectrum of a Noetherian factorial domain, a prime divisor is the divisor of a rational
function. -/
private theorem exists_units_orderAt_eq_one_of_factorial (t : Spec R) (ht : coheight t = 1) :
    ∃ ψ : (Spec R).GenericFunctionsˣ, (Spec R).orderAt ψ t = 1 ∧
      ∀ t' : Spec R, t' ≠ t → (Spec R).orderAt ψ t' = 0 := by
  have : t.asIdeal.IsPrime := t.isPrime
  have hheight : t.asIdeal.height = 1 := by rw [idealHeight_eq_coheight R t]; exact ht
  have h0 : t.asIdeal ≠ ⊥ := fun h ↦ by
    rw [h, Ideal.height_bot] at hheight
    exact zero_ne_one hheight
  obtain ⟨π, hπt, hπ⟩ := t.isPrime.exists_mem_prime_of_ne_bot h0
  have hspan : Ideal.span {π} = t.asIdeal :=
    span_singleton_eq_of_prime_of_height_eq_one hπ hπt hheight
  let s : Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).inv π
  have hs0 : s ≠ 0 := (map_ne_zero_iff _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).1).2 hπ.ne_zero
  obtain ⟨ψ, η, hval⟩ := exists_units_stalkSpecializes_germ hs0
  refine ⟨ψ, ?_, fun t' hne ↦ ?_⟩
  · obtain ⟨h, h'⟩ := hval t
    have := isDiscreteValuationRing_stalk_of_coheight_eq_one ht
    refine Scheme.orderAt_eq_one_of_irreducible h ht ?_ h'
    exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2
      (maximalIdeal_stalk_eq_span_toStalk t hspan)
  · by_cases ht' : coheight t' = 1
    swap
    · exact Scheme.orderAt_of_coheight_ne_one _ ht'
    obtain ⟨h, h'⟩ := hval t'
    refine Scheme.orderAt_eq_zero_of_isUnit_of_specializes h ?_ h'
    exact ((Spec R).mem_basicOpen s t' trivial).1
      (mem_basicOpen_of_coheight_eq_one ht ht' hne hspan)

/-- **A Weil divisor on the spectrum of a Noetherian factorial domain is principal**
([Stacks, Tag 0BE9]). -/
theorem AlgebraicCycle.IsWeilDivisor.exists_principalCycle_eq_of_factorial
    {D : AlgebraicCycle (Spec R) ℤ} (hD : D.IsWeilDivisor) :
    ∃ ψ : (Spec R).GenericFunctionsˣ, principalCycle (ψ : (Spec R).GenericFunctions) = D := by
  classical
  have hfin : D.support.Finite := AlgebraicCycle.finite_support D
  choose! ψ h₁ h₂ using fun t (ht : D t ≠ 0) ↦
    exists_units_orderAt_eq_one_of_factorial (R := R) t (hD ht)
  refine ⟨∏ t ∈ hfin.toFinset, ψ t ^ D t, ?_⟩
  ext x
  rw [principalCycle_apply]
  refine Multiplicative.ofAdd.injective ?_
  rw [← Scheme.orderAtHom_apply, map_prod]
  by_cases hx : D x = 0
  · rw [hx, ofAdd_zero]
    refine Finset.prod_eq_one fun t ht ↦ ?_
    have h : D t ≠ 0 := hfin.mem_toFinset.1 ht
    rw [Scheme.orderAtHom_apply, Scheme.orderAt_units_zpow,
      h₂ t h x (fun e ↦ h (e ▸ hx)), mul_zero, ofAdd_zero]
  rw [Finset.prod_eq_single x]
  · rw [Scheme.orderAtHom_apply, Scheme.orderAt_units_zpow, h₁ x hx, mul_one]
  · intro t ht htx
    rw [Scheme.orderAtHom_apply, Scheme.orderAt_units_zpow,
      h₂ t (hfin.mem_toFinset.1 ht) x htx.symm, mul_zero, ofAdd_zero]
  · exact fun h ↦ absurd (hfin.mem_toFinset.2 hx) h

end AlgebraicGeometry
