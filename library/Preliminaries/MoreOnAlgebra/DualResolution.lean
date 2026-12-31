/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.LocalRing.Module

/-!
# Two-term complexes with torsion cokernel and their duals

For a resolution `0 → P₁ → P₀ → C → 0` by projective modules, the cokernel of `P₀^* → P₁^*` depends
only on `C`.  Over a local domain with maximal ideal `(ϖ) ≠ 0`, let `d : M₀ ⟶ M₁` be a map of finite
free modules, `M₀` of rank one, with torsion cokernel.  Its dual resolves a cyclic module `R/𝔄`.  If
`𝔄` is the maximal ideal `𝔪`, comparison with the Koszul resolution of `R/𝔪` shows that the cokernel
of `d` is `R/𝔪`.

## Main results

* `LinearMap.nonempty_quotient_range_dualMap_equiv`: the independence of the resolution.
* `LinearMap.range_eval_dualMap_eq_maximalIdeal`: the condition for `𝔄 = 𝔪`.
* `LinearMap.nonempty_quotient_range_equiv_quotient_maximalIdeal`: the cokernel of `d`.

## References

* [Mum70] D. Mumford, *Abelian varieties*, Section 13
-/

public section

open Module

namespace LinearMap

variable {R : Type*} [CommRing R]

section Coker

variable {P₀ P₁ Q₀ Q₁ C : Type*} [AddCommGroup P₀] [AddCommGroup P₁] [AddCommGroup Q₀]
  [AddCommGroup Q₁] [AddCommGroup C] [Module R P₀] [Module R P₁] [Module R Q₀] [Module R Q₁]
  [Module R C]

/-- The identity of `C` lifts to a map of its resolutions of length one. -/
theorem exists_lift_of_exact [Projective R P₀] [Projective R P₁] {i : P₁ →ₗ[R] P₀}
    {p : P₀ →ₗ[R] C} {j : Q₁ →ₗ[R] Q₀} {q : Q₀ →ₗ[R] C} (hi : p ∘ₗ i = 0)
    (hj : Function.Exact j q) (hq : Function.Surjective q) :
    ∃ (f₀ : P₀ →ₗ[R] Q₀) (f₁ : P₁ →ₗ[R] Q₁), q ∘ₗ f₀ = p ∧ j ∘ₗ f₁ = f₀ ∘ₗ i := by
  obtain ⟨f₀, h₀⟩ := projective_lifting_property q p hq
  have h (x : P₁) : f₀ (i x) ∈ range j := (hj _).1 (by
    rw [← comp_apply q, h₀, ← comp_apply p, hi, zero_apply])
  obtain ⟨f₁, h₁⟩ := projective_lifting_property j.rangeRestrict ((f₀ ∘ₗ i).codRestrict _ h)
    j.surjective_rangeRestrict
  exact ⟨f₀, f₁, h₀, ext fun x ↦ congrArg Subtype.val (LinearMap.congr_fun h₁ x)⟩

/-- An endomorphism of a resolution over the identity of `C` induces the identity on the cokernel of
the dual. -/
theorem dualMap_sub_mem_range [Projective R P₀] {i : P₁ →ₗ[R] P₀} {p : P₀ →ₗ[R] C}
    (hi : Function.Injective i) (hip : Function.Exact i p) {f₀ : P₀ →ₗ[R] P₀} {f₁ : P₁ →ₗ[R] P₁}
    (h₀ : p ∘ₗ f₀ = p) (h₁ : i ∘ₗ f₁ = f₀ ∘ₗ i) (φ : Dual R P₁) :
    f₁.dualMap φ - φ ∈ range i.dualMap := by
  have h (x : P₀) : f₀ x - x ∈ range i := (hip _).1 (by
    rw [map_sub, ← comp_apply p, h₀, sub_self])
  obtain ⟨s, hs⟩ := projective_lifting_property i.rangeRestrict
    ((f₀ - LinearMap.id).codRestrict _ h) i.surjective_rangeRestrict
  have hs' (x : P₀) : i (s x) = f₀ x - x := congrArg Subtype.val (LinearMap.congr_fun hs x)
  refine ⟨φ ∘ₗ s, ext fun x ↦ ?_⟩
  have : s (i x) = f₁ x - x := hi (by
    rw [hs', map_sub, ← comp_apply i, h₁, comp_apply])
  simp [this]

/-- **The dual of a resolution of length one by projective modules**: the cokernel of the dual does
not depend on the resolution. -/
theorem nonempty_quotient_range_dualMap_equiv [Projective R P₀] [Projective R P₁]
    [Projective R Q₀] [Projective R Q₁] {i : P₁ →ₗ[R] P₀} {p : P₀ →ₗ[R] C} {j : Q₁ →ₗ[R] Q₀}
    {q : Q₀ →ₗ[R] C} (hi : Function.Injective i) (hip : Function.Exact i p)
    (hp : Function.Surjective p) (hj : Function.Injective j) (hjq : Function.Exact j q)
    (hq : Function.Surjective q) :
    Nonempty ((Dual R P₁ ⧸ range i.dualMap) ≃ₗ[R] Dual R Q₁ ⧸ range j.dualMap) := by
  obtain ⟨f₀, f₁, hf₀, hf₁⟩ := exists_lift_of_exact hip.linearMap_comp_eq_zero hjq hq
  obtain ⟨g₀, g₁, hg₀, hg₁⟩ := exists_lift_of_exact hjq.linearMap_comp_eq_zero hip hp
  have hF : range j.dualMap ≤ (range i.dualMap).comap f₁.dualMap := by
    rintro _ ⟨φ, rfl⟩
    exact ⟨f₀.dualMap φ, by rw [← comp_apply, ← comp_apply, dualMap_comp_dualMap,
      dualMap_comp_dualMap, hf₁]⟩
  have hG : range i.dualMap ≤ (range j.dualMap).comap g₁.dualMap := by
    rintro _ ⟨φ, rfl⟩
    exact ⟨g₀.dualMap φ, by rw [← comp_apply, ← comp_apply, dualMap_comp_dualMap,
      dualMap_comp_dualMap, hg₁]⟩
  refine ⟨.ofLinearMap (Submodule.mapQ _ _ g₁.dualMap hG) (Submodule.mapQ _ _ f₁.dualMap hF) ?_ ?_⟩
  · refine Submodule.linearMap_qext _ (ext fun φ ↦ (Submodule.Quotient.eq _).2 ?_)
    exact dualMap_sub_mem_range (f₀ := f₀ ∘ₗ g₀) (f₁ := f₁ ∘ₗ g₁) hj hjq
      (by rw [← comp_assoc, hf₀, hg₀]) (by rw [← comp_assoc, hf₁, comp_assoc, hg₁, comp_assoc]) φ
  · refine Submodule.linearMap_qext _ (ext fun φ ↦ (Submodule.Quotient.eq _).2 ?_)
    exact dualMap_sub_mem_range (f₀ := g₀ ∘ₗ f₀) (f₁ := g₁ ∘ₗ f₁) hi hip
      (by rw [← comp_assoc, hg₀, hf₀]) (by rw [← comp_assoc, hg₁, comp_assoc, hf₁, comp_assoc]) φ

end Coker

section Local

variable [IsDomain R] [IsLocalRing R] {ϖ : R}
  (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ}) (h0 : ϖ ≠ 0)

omit [IsDomain R] in
include hϖ in
/-- The resolution `0 → R → R → R/𝔪 → 0`, the Koszul complex of `ϖ`, and its dual. -/
theorem nonempty_quotient_range_dualMap_mulLeft_equiv :
    Nonempty ((Dual R R ⧸ range (mulLeft R ϖ).dualMap) ≃ₗ[R] R ⧸ IsLocalRing.maximalIdeal R) := by
  refine ⟨Submodule.Quotient.equiv _ _ (ringLmapEquivSelf R R R) ?_⟩
  ext a
  rw [hϖ, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨_, ⟨φ, rfl⟩, rfl⟩
    exact ⟨φ 1, congrArg φ (mul_one ϖ) |>.trans (by
      rw [← smul_eq_mul, ← φ.map_smul, smul_eq_mul, mul_one])⟩
  · rintro ⟨b, rfl⟩
    exact ⟨_, ⟨toSpanSingleton R R b, rfl⟩, by simp⟩

variable {M₀ M₁ : Type*} [AddCommGroup M₀] [AddCommGroup M₁] [Module R M₀] [Module R M₁]
  [Free R M₁] [Module.Finite R M₁] (v : Basis Unit R M₀) (d : M₀ →ₗ[R] M₁)

omit [IsLocalRing R] [Module.Finite R M₁] [Free R M₁] in
include h0 in
/-- The dual of a map with torsion cokernel is injective. -/
theorem injective_dualMap_of_forall_exists_smul_mem
    (htor : ∀ y : M₁, ∃ n : ℕ, ϖ ^ n • y ∈ range d) : Function.Injective d.dualMap := by
  refine (injective_iff_map_eq_zero _).2 fun φ hφ ↦ ext fun y ↦ ?_
  obtain ⟨n, x, hx⟩ := htor y
  have : ϖ ^ n * φ y = 0 := by
    rw [← smul_eq_mul, ← map_smul, ← hx]
    exact LinearMap.congr_fun hφ x
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero n h0)

omit [IsDomain R] [IsLocalRing R] in
/-- If all functionals take values in `(a)` at `y`, then `y` is a multiple of `a`. -/
theorem exists_eq_smul_of_forall_dvd {a : R} {y : M₁} (h : ∀ ψ : Dual R M₁, a ∣ ψ y) :
    ∃ z, y = a • z := by
  let b := Free.chooseBasis R M₁
  choose c hc using fun i ↦ h (b.coord i)
  refine ⟨∑ i, c i • b i, b.ext_elem fun i ↦ ?_⟩
  rw [map_smul, Finsupp.smul_apply, b.repr_sum_self, smul_eq_mul, ← hc, b.coord_apply]

include hϖ h0 in
/-- The ideal `𝔄` with `M₀^* / M₁^* ≅ R/𝔄` is the maximal ideal if the generator of `M₀` is in the
kernel of `d` modulo `ϖ`, and `ϖ` kills the kernel of `d` modulo `ϖ²`. -/
theorem range_eval_dualMap_eq_maximalIdeal (h₁ : ∃ y, d (v ()) = ϖ • y)
    (h₂ : ∀ x : M₀, (∃ y, d x = ϖ ^ 2 • y) → ∃ z, ϖ • x = ϖ ^ 2 • z) :
    range (Dual.eval R M₁ (d (v ()))) = IsLocalRing.maximalIdeal R := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨ψ, rfl⟩
    obtain ⟨y, hy⟩ := h₁
    rw [hϖ, Dual.eval_apply, hy, map_smul]
    exact Ideal.mem_span_singleton.2 ⟨_, rfl⟩
  have hu : ¬ IsUnit ϖ := fun h ↦ (IsLocalRing.mem_maximalIdeal ϖ).1
    (hϖ ▸ Ideal.mem_span_singleton_self ϖ) h
  have : ¬ ∀ ψ : Dual R M₁, ϖ ^ 2 ∣ ψ (d (v ())) := fun h ↦ by
    obtain ⟨z, hz⟩ := h₂ _ (exists_eq_smul_of_forall_dvd h)
    have := congrArg (v.coord ()) hz
    rw [(v.coord ()).map_smul, (v.coord ()).map_smul, v.coord_apply, v.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, pow_two, mul_assoc] at this
    exact hu (.of_mul_eq_one _ (mul_left_cancel₀ h0 this.symm))
  push Not at this
  obtain ⟨ψ, hψ⟩ := this
  obtain ⟨y, hy⟩ := h₁
  have hy' : ψ (d (v ())) = ϖ * ψ y := by rw [hy, map_smul, smul_eq_mul]
  have hun : IsUnit (ψ y) := by
    by_contra h
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (hϖ ▸ (IsLocalRing.mem_maximalIdeal _).2 h)
    exact hψ ⟨c, by rw [hy', hc, pow_two, mul_assoc]⟩
  obtain ⟨w, hw⟩ := hun
  rw [hϖ, Ideal.span_singleton_le_iff_mem]
  exact ⟨(↑w⁻¹ : R) • ψ, by
    rw [map_smul, Dual.eval_apply, hy', ← hw, smul_eq_mul, mul_comm ϖ, Units.inv_mul_cancel_left]⟩

include hϖ h0 in
/-- **[Mum70, Section 13]**, in dimension one.  Let `d : M₀ ⟶ M₁` be a map of
finite free modules over a local domain with maximal ideal `(ϖ) ≠ 0`, with `M₀` of rank one and
torsion cokernel.  The dual complex resolves a cyclic module `R/𝔄`.  Suppose that `d` is zero
modulo `ϖ`, and that `ϖ` kills the kernel of `d` modulo `ϖ²`, which is
`Hom(R/𝔄, R/(ϖ²))`.  Then `𝔄 = 𝔪`, the dual complex is homotopy equivalent to the Koszul complex,
and the cokernel of `d` is `R/𝔪`. -/
theorem nonempty_quotient_range_equiv_quotient_maximalIdeal
    (htor : ∀ y : M₁, ∃ n : ℕ, ϖ ^ n • y ∈ range d) (h₁ : ∃ y, d (v ()) = ϖ • y)
    (h₂ : ∀ x : M₀, (∃ y, d x = ϖ ^ 2 • y) → ∃ z, ϖ • x = ϖ ^ 2 • z) :
    Nonempty ((M₁ ⧸ range d) ≃ₗ[R] R ⧸ IsLocalRing.maximalIdeal R) := by
  have : Free R M₀ := .of_basis v
  have : Module.Finite R M₀ := .of_basis v
  let I := IsLocalRing.maximalIdeal R
  have h𝔄 : _ = I := range_eval_dualMap_eq_maximalIdeal hϖ h0 v d h₁ h₂
  let ε : Dual R M₀ →ₗ[R] R := Dual.eval R M₀ (v ())
  have hε : Function.Bijective ε := by
    refine ⟨fun φ ψ h ↦ v.ext fun _ ↦ h, fun a ↦ ⟨a • v.coord (), ?_⟩⟩
    simp [ε]
  have hi := injective_dualMap_of_forall_exists_smul_mem h0 d htor
  have hip : Function.Exact d.dualMap (I.mkQ ∘ₗ ε) := by
    refine exact_iff.2 (Submodule.ext fun φ ↦ ?_)
    rw [mem_ker, comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← h𝔄]
    exact ⟨fun ⟨ψ, h⟩ ↦ ⟨ψ, hε.1 h⟩, fun ⟨ψ, h⟩ ↦ ⟨ψ, congrArg ε h⟩⟩
  have hj : Function.Exact (mulLeft R ϖ) I.mkQ := exact_iff.2 (by
    rw [Submodule.ker_mkQ]
    ext a
    simp [I, hϖ, Ideal.mem_span_singleton, dvd_def, eq_comm])
  obtain ⟨e⟩ := nonempty_quotient_range_dualMap_equiv hi hip
    (I.mkQ_surjective.comp hε.2) (mul_right_injective₀ h0) hj I.mkQ_surjective
  obtain ⟨e'⟩ := nonempty_quotient_range_dualMap_mulLeft_equiv hϖ
  refine ⟨(Submodule.Quotient.equiv _ _ (evalEquiv R M₁) ?_).trans (e.trans e')⟩
  exact (range_comp _ _).symm.trans
    (range_comp_of_range_eq_top d.dualMap.dualMap (evalEquiv R M₀).range)

end Local
end LinearMap
