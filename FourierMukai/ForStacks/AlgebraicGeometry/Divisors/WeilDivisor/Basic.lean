/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.WeilDivisor.Defs
public import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary.PrincipalCycle

/-!
# Properties of Weil divisors with rational coefficients

## Main results

* `AlgebraicGeometry.AlgebraicCycle.coe_closedSupport`: the support is the union of the prime
  divisors with nonzero coefficient.
* `AlgebraicGeometry.principalCycle_mul`: $\operatorname{div}(fg) = \operatorname{div}(f) +
  \operatorname{div}(g)$.
* `AlgebraicGeometry.principalCycle_eq`: on an integral scheme the divisor of a rational function is
  AxiomMath's.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.2 (1).
* [Stacks Project, Tag 0BE3](https://stacks.math.columbia.edu/tag/0BE3)
-/

public section

open CategoryTheory TopologicalSpace Order Topology

universe u

namespace AlgebraicGeometry

variable {W : Scheme.{u}}

/-! ### Divisors with rational coefficients -/

namespace AlgebraicCycle

variable {R T : Type*} [Zero R] [Zero T]

/-- A change of coefficients maps Weil divisors to Weil divisors. -/
theorem IsWeilDivisor.mapRange {D : AlgebraicCycle W R} (hD : D.IsWeilDivisor) {φ : R → T}
    (hφ : φ 0 = 0) : IsWeilDivisor (X := W) (D.mapRange φ hφ) :=
  (D.support_mapRange_subset φ hφ).trans hD

@[simp]
theorem toRat_apply (D : AlgebraicCycle W ℤ) (x : W) : D.toRat x = D x := rfl

@[simp]
theorem roundUp_apply (D : AlgebraicCycle W ℚ) (x : W) : D.roundUp x = ⌈D x⌉ := rfl

@[simp]
theorem roundDown_apply (D : AlgebraicCycle W ℚ) (x : W) : D.roundDown x = ⌊D x⌋ := rfl

theorem IsWeilDivisor.toRat {D : AlgebraicCycle W ℤ} (hD : D.IsWeilDivisor) :
    D.toRat.IsWeilDivisor := hD.mapRange _

theorem IsWeilDivisor.roundUp {D : AlgebraicCycle W ℚ} (hD : D.IsWeilDivisor) :
    D.roundUp.IsWeilDivisor := hD.mapRange _

theorem IsWeilDivisor.roundDown {D : AlgebraicCycle W ℚ} (hD : D.IsWeilDivisor) :
    D.roundDown.IsWeilDivisor := hD.mapRange _

/-- **The support is the union of the prime divisors with nonzero coefficient**, since the family of
the coefficients is locally finite. -/
theorem coe_closedSupport (D : AlgebraicCycle W R) :
    (D.closedSupport : Set W) = ⋃ x ∈ D.support, closure {x} := by
  have h : LocallyFinite fun x : D.support ↦ ({x.1} : Set W) := fun z ↦ by
    obtain ⟨t, ht, hfin⟩ := D.supportLocallyFiniteWithinDomain' z trivial
    refine ⟨t, ht, (hfin.preimage Subtype.val_injective.injOn).subset ?_⟩
    rintro x ⟨_, rfl, hx⟩
    exact ⟨hx, x.2⟩
  change closure D.support = _
  rw [Set.biUnion_eq_iUnion, ← h.closure_iUnion, Set.iUnion_of_singleton_coe]

theorem mem_closedSupport_iff {D : AlgebraicCycle W R} {w : W} :
    w ∈ D.closedSupport ↔ ∃ x, D x ≠ 0 ∧ x ⤳ w := by
  rw [← SetLike.mem_coe, coe_closedSupport]
  simp [specializes_iff_mem_closure]

end AlgebraicCycle

/-- On a compact scheme a divisor has finitely many nonzero coefficients. -/
theorem AlgebraicCycle.finite_support {R : Type*} [Zero R] [CompactSpace W]
    (D : AlgebraicCycle W R) : (Function.support D).Finite := by
  choose t ht hfin using fun x : W ↦ D.supportLocallyFiniteWithinDomain' x trivial
  obtain ⟨S, -, hS⟩ := isCompact_univ.elim_nhds_subcover t fun x _ ↦ ht x
  refine (S.finite_toSet.biUnion fun x _ ↦ hfin x).subset fun x hx ↦ ?_
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hS (Set.mem_univ x))
  exact Set.mem_biUnion hy ⟨hxy, hx⟩

/-- A point `x` of codimension one has a neighbourhood which contains no other point of codimension
one at which a given divisor has a nonzero coefficient. -/
theorem exists_opens_forall_apply_eq_zero {R : Type*} [Zero R] (D : AlgebraicCycle W R) {x : W}
    (hx : coheight x = 1) : ∃ V : W.Opens, x ∈ V ∧
      ∀ z ∈ V, coheight z = 1 → z ≠ x → D z = 0 := by
  obtain ⟨t, ht, hfin⟩ := D.supportLocallyFiniteWithinDomain x (Set.mem_univ x)
  obtain ⟨O, hOt, hO, hxO⟩ := mem_nhds_iff.mp ht
  let S : Set W := {z ∈ t ∩ D.support | coheight z = 1 ∧ z ≠ x}
  have hS : S.Finite := hfin.subset fun z hz ↦ hz.1
  refine ⟨⟨O ∩ (⋃ z ∈ S, closure {z})ᶜ, hO.inter
    (hS.isClosed_biUnion fun _ _ ↦ isClosed_closure).isOpen_compl⟩, ⟨hxO, ?_⟩, ?_⟩
  · simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    intro z hz hzx
    have hzx' : z ⤳ x := specializes_iff_mem_closure.2 hzx
    have hlt : x < z := lt_iff_le_not_ge.2 ⟨hzx', fun h ↦ hz.2.2 (hzx'.antisymm h).eq⟩
    have := Order.coheight_strictAnti hlt (by rw [hz.2.1]; exact ENat.natCast_lt_top 1)
    rw [hx, hz.2.1] at this
    exact lt_irrefl _ this
  · rintro z ⟨hzO, hz⟩ h1 hzx
    by_contra h0
    exact hz (Set.mem_biUnion (show z ∈ S from ⟨⟨hOt hzO, h0⟩, h1, hzx⟩) (subset_closure rfl))

/-! ### The divisor of a rational function -/

variable [IsNormal W] [IsLocallyNoetherian W]

@[simp]
theorem principalCycle_apply (f : W.GenericFunctions) (x : W) :
    principalCycle f x = W.orderAt f x := rfl

theorem isWeilDivisor_principalCycle (f : W.GenericFunctions) :
    (principalCycle f).IsWeilDivisor := by
  intro x hx
  by_contra h1
  exact hx (Scheme.orderAt_of_coheight_ne_one f h1)

/-- On an integral scheme, the divisor of a rational function is AxiomMath's
`Stacks.Chow.principalCycle` ([Stacks, Tag 0BE3]). -/
theorem principalCycle_eq [IsIntegral W] (f : W.GenericFunctions) :
    principalCycle f = Stacks.Chow.principalCycle W (W.genericFunctionsEquiv f) := by
  ext x
  exact Scheme.orderAt_eq_ord f x

/-- $\operatorname{div}(fg) = \operatorname{div}(f) + \operatorname{div}(g)$. -/
theorem principalCycle_mul {f g : W.GenericFunctions} (hf : ∀ η, f η ≠ 0) (hg : ∀ η, g η ≠ 0) :
    principalCycle (f * g) = principalCycle f + principalCycle g := by
  ext x
  exact Scheme.orderAt_mul (hf _) (hg _)

/-! ### The sections of the sheaf of a divisor -/

/-- The condition depends only on the values of the function on the components which meet `U`. -/
theorem IsDivisorSection.congr {D : AlgebraicCycle W ℤ} {U : W.Opens} {f g : W.GenericFunctions}
    (hf : IsDivisorSection D U f) (hfg : ∀ η : genericPoints W, η.1 ∈ U → f η = g η) :
    IsDivisorSection D U g := fun x hx h1 h0 ↦ by
  have e := hfg _ ((W.componentGenericPoint_specializes x).mem_open U.isOpen hx)
  rw [← Scheme.orderAt_congr e]
  exact hf x hx h1 (e ▸ h0)

theorem IsDivisorSection.mono {D : AlgebraicCycle W ℤ} {U V : W.Opens} {f : W.GenericFunctions}
    (hf : IsDivisorSection D U f) (hVU : V ≤ U) : IsDivisorSection D V f :=
  fun x hx ↦ hf x (hVU hx)

theorem IsDivisorSection.add {D : AlgebraicCycle W ℤ} {U : W.Opens} {f g : W.GenericFunctions}
    (hf : IsDivisorSection D U f) (hg : IsDivisorSection D U g) : IsDivisorSection D U (f + g) := by
  intro x hx h1 h0
  by_cases hf0 : f (W.componentGenericPoint x) = 0
  · have e : (f + g) (W.componentGenericPoint x) = g (W.componentGenericPoint x) := by
      rw [Pi.add_apply, hf0, zero_add]
    rw [Scheme.orderAt_congr e]
    exact hg x hx h1 (e ▸ h0)
  by_cases hg0 : g (W.componentGenericPoint x) = 0
  · have e : (f + g) (W.componentGenericPoint x) = f (W.componentGenericPoint x) := by
      rw [Pi.add_apply, hg0, add_zero]
    rw [Scheme.orderAt_congr e]
    exact hf x hx h1 (e ▸ h0)
  have h2 := Scheme.min_orderAt_le_orderAt_add h0
  have h3 := hf x hx h1 hf0
  have h4 := hg x hx h1 hg0
  rcases min_le_iff.1 h2 with h | h <;> linarith

/-- The condition is stable under multiplication by functions which are regular on `U`. -/
theorem IsDivisorSection.mul {D : AlgebraicCycle W ℤ} {U : W.Opens} {f g : W.GenericFunctions}
    (hf : IsDivisorSection D U f) (hg : ∀ x ∈ U, coheight x = 1 → 0 ≤ W.orderAt g x) :
    IsDivisorSection D U (g * f) := by
  intro x hx h1 h0
  have hg0 : g (W.componentGenericPoint x) ≠ 0 := left_ne_zero_of_mul h0
  have hf0 : f (W.componentGenericPoint x) ≠ 0 := right_ne_zero_of_mul h0
  rw [Scheme.orderAt_mul hg0 hf0]
  linarith [hf x hx h1 hf0, hg x hx h1]

/-- If $D \leq 0$, the sections of $\mathcal{O}_W(D)$ have no poles. -/
theorem IsDivisorSection.orderAt_nonneg {D : AlgebraicCycle W ℤ} (hD : D ≤ 0) {U : W.Opens}
    {f : W.GenericFunctions} (hf : IsDivisorSection D U f) {x : W} (hx : x ∈ U) :
    0 ≤ W.orderAt f x := by
  by_cases h1 : coheight x = 1
  · by_cases h0 : f (W.componentGenericPoint x) = 0
    · exact (Scheme.orderAt_eq_zero_of_apply_eq_zero h0).ge
    · have h2 : D x ≤ 0 := hD x
      linarith [hf x hx h1 h0]
  · exact (Scheme.orderAt_of_coheight_ne_one f h1).ge

end AlgebraicGeometry
