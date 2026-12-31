/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/Criteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.BigOperators.Sym
public import Mathlib.RingTheory.DividedPowers.Padic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Preliminaries.Tags.StacksAttribute

/-!
# Criteria for the existence of divided powers

## Main results

* `DividedPowers.instSubsingletonDividedPowers`: an ideal of a torsion-free ring has at most one
  divided power structure.
* `DividedPowers.exists_dividedPowers_iff_factorial_mul_eq_pow`: over a torsion-free ring,
  operations `γₙ` on an ideal are divided powers if and only if `n! · γₙ(x) = xⁿ`.
* `DividedPowers.nonempty_dividedPowers_iff_exists_generators_pow_mem_factorial_mul`: an ideal `I`
  of a torsion-free ring has divided powers if and only if it has generators `x` with
  `xⁿ ∈ (n!) I` for all `n ≥ 1`.
* `DividedPowers.exists_dividedPowers_of_axioms_on_generators`: the product and composition axioms
  need only be checked on generators of the ideal.
* `DividedPowers.existsUnique_on_ideal_add`: divided powers on `I` and `J` that agree on `I ⊓ J`
  extend uniquely to `I + J`.

## Implementation notes

In Mathlib a divided power operation is a map of the ambient ring, zero outside the ideal. That
given operations on an ideal are divided powers therefore means that they agree on the ideal with
a `DividedPowers` structure.

## References

* [Stacks Project, Tag 07GM](https://stacks.math.columbia.edu/tag/07GM)
* [Stacks Project, Tag 07GP](https://stacks.math.columbia.edu/tag/07GP)
* [Stacks Project, Tag 07GQ](https://stacks.math.columbia.edu/tag/07GQ)
-/

@[expose] public section

namespace DividedPowers

add_to_stacks 07GM "factorial_identity" DividedPowers.factorial_mul_dpow_eq_pow

/-- An ideal of a ring torsion-free as a `ℤ`-module has at most one divided power structure. -/
@[stacks 07GM "uniqueness"]
instance instSubsingletonDividedPowers {A : Type*} [CommRing A]
    [Module.IsTorsionFree ℤ A] (I : Ideal A) : Subsingleton (DividedPowers I) := by
  refine ⟨fun γ δ ↦ DividedPowers.ext γ δ (fun n x hx ↦ ?_)⟩
  apply smul_right_injective A (r := (n.factorial : ℤ)) (by positivity)
  simp [γ.factorial_mul_dpow_eq_pow hx, δ.factorial_mul_dpow_eq_pow hx]

section FactorialCriterion

open scoped TensorProduct

/-- Over a torsion-free commutative ring, maps `γₙ` on an ideal are divided power operations if and
only if `n! · γₙ(x) = xⁿ` for all `n > 0`. -/
@[stacks 07GM "factorial_criterion"]
theorem exists_dividedPowers_iff_factorial_mul_eq_pow
    {A : Type*} [CommRing A] [Module.IsTorsionFree ℤ A] (I : Ideal A)
    (γ : ℕ → I → I) :
    (∃ dp : DividedPowers I,
        ∀ (n : ℕ) (x : I), 0 < n → dp.dpow n (x : A) = (γ n x : A)) ↔
      ∀ (n : ℕ) (x : I), 0 < n →
        (n.factorial : A) * (γ n x : A) = (x : A) ^ n := by
  constructor
  · rintro ⟨dp, hdp⟩ n x hn
    simpa [← hdp n x hn] using dp.factorial_mul_dpow_eq_pow x.property
  · intro hγ
    classical
    let f : A →+* ℚ ⊗[ℤ] A := (Algebra.TensorProduct.includeRight : A →ₐ[ℤ] ℚ ⊗[ℤ] A).toRingHom
    have hf : Function.Injective f :=
      Algebra.TensorProduct.includeRight_injective Rat.intCast_injective
    let dpQ : DividedPowers (I.map f) := RatAlgebra.dividedPowers (I.map f)
    have hmap (n : ℕ) (x : I) (hn : 0 < n) : f (γ n x) = dpQ.dpow n (f x) := by
      apply (IsUnit.natCast_factorial_of_algebra ℚ n).mul_left_cancel
      rw [dpQ.factorial_mul_dpow_eq_pow (Ideal.mem_map_of_mem f x.property)]
      simpa using congrArg f (hγ n x hn)
    let dp : DividedPowers I := ofInjective I (I.map f) f hf dpQ rfl fun n x hx ↦ by
      rcases n.eq_zero_or_pos with rfl | hn
      · exact ⟨1, fun h ↦ (h rfl).elim, by
          rw [map_one, dpQ.dpow_zero (Ideal.mem_map_of_mem f hx)]⟩
      · exact ⟨γ n ⟨x, hx⟩, fun _ ↦ (γ n ⟨x, hx⟩).property, hmap n ⟨x, hx⟩ hn⟩
    refine ⟨dp, fun n x hn ↦ ?_⟩
    apply smul_right_injective A (r := (n.factorial : ℤ)) (by positivity)
    simpa [dp.factorial_mul_dpow_eq_pow x.property] using (hγ n x hn).symm

end FactorialCriterion

section GeneratorCriterion

/-- If the positive powers of `x` and of `y` lie in `(n!) I`, so do those of `x + y`. -/
private lemma factorial_pow_mem_add {A : Type*} [CommRing A] (I : Ideal A)
    {x y : A}
    (hx : ∀ n : ℕ, 0 < n → x ^ n ∈ Ideal.span {(n.factorial : A)} * I)
    (hy : ∀ n : ℕ, 0 < n → y ^ n ∈ Ideal.span {(n.factorial : A)} * I) :
    ∀ n : ℕ, 0 < n → (x + y) ^ n ∈ Ideal.span {(n.factorial : A)} * I := by
  intro n hn
  rw [add_pow]
  refine Ideal.sum_mem _ fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  by_cases hk0 : k = 0
  · subst k
    simpa using hy n hn
  by_cases hke : k = n
  · subst k
    simpa using hx n hn
  obtain ⟨u, hu, hu_eq⟩ := Ideal.mem_span_singleton_mul.mp (hx k (Nat.pos_of_ne_zero hk0))
  obtain ⟨v, hv, hv_eq⟩ := Ideal.mem_span_singleton_mul.mp (hy (n-k) (by lia))
  have hf : (n.choose k : A) * (k.factorial : A) * ((n-k).factorial : A) =
      (n.factorial : A) := by
    simpa only [Nat.cast_mul] using congrArg (fun t : ℕ ↦ (t : A))
      (Nat.choose_mul_factorial_mul_factorial hkn)
  apply Ideal.mem_span_singleton_mul.mpr
  refine ⟨u * v, I.mul_mem_right v hu, ?_⟩
  calc
    (n.factorial : A) * (u * v) =
        ((k.factorial : A) * u) * (((n-k).factorial : A) * v) * (n.choose k : A) := by
          rw [← hf]; ring
    _ = x ^ k * y ^ (n-k) * (n.choose k : A) := by rw [hu_eq, hv_eq]

/-- An ideal `I` of a torsion-free commutative ring has a divided power structure if and only if it
has a set of generators `s` with `x ^ n ∈ (n!) I` for all `x ∈ s` and `n ≥ 1`. -/
@[stacks 07GM "generator_criterion"]
lemma nonempty_dividedPowers_iff_exists_generators_pow_mem_factorial_mul
    {A : Type*} [CommRing A] [HasUniqueDiv A] (I : Ideal A) :
    Nonempty (DividedPowers I) ↔
      ∃ s : Set A, (Ideal.span s = I ∧
        ∀ x ∈ s, ∀ n : ℕ, (1 ≤ n →
          x ^ n ∈ Ideal.span {(n.factorial : A)} * I)) := by
  constructor
  · rintro ⟨dp⟩
    refine ⟨(I : Set A), Ideal.span_eq I, ?_⟩
    exact fun x hx n hn ↦ Ideal.mem_span_singleton_mul.mpr
      ⟨dp.dpow n x, dp.dpow_mem (by lia) hx, dp.factorial_mul_dpow_eq_pow hx⟩
  · rintro ⟨s, hs, hgen⟩
    have hQ (x : A) (hx : x ∈ Ideal.span s) :
        ∀ n : ℕ, 0 < n → x ^ n ∈ Ideal.span {(n.factorial : A)} * I := by
      induction hx using Submodule.span_induction with
      | mem x hx => exact hgen x hx
      | zero => exact fun n hn ↦ by simp [zero_pow hn.ne']
      | add x y _ _ ihx ihy => exact factorial_pow_mem_add I ihx ihy
      | smul a x _ ihx =>
        exact fun n hn ↦ by
          rw [smul_eq_mul, mul_pow]
          exact Ideal.mul_mem_left _ _ (ihx n hn)
    have hγ (n : ℕ) (x : I) : ∃ y : I, 0 < n → (n.factorial : A) * y = (x : A) ^ n := by
      rcases n.eq_zero_or_pos with rfl | hn
      · exact ⟨0, fun h ↦ absurd h (lt_irrefl 0)⟩
      · obtain ⟨y, hy, h⟩ := Ideal.mem_span_singleton_mul.mp (hQ x (hs.symm ▸ x.property) n hn)
        exact ⟨⟨y, hy⟩, fun _ ↦ h⟩
    choose γ hγ using hγ
    exact ⟨((exists_dividedPowers_iff_factorial_mul_eq_pow I γ).mpr hγ).choose⟩

end GeneratorCriterion

section AxiomsOnGenerators

open Finset Nat Ideal Polynomial

/-- The coefficient in the expansion of `γₘ(γₙ(a + b))` attached to the `i`th factor of a multiset
`k` of indices at most `n`. -/
private def compCoeff (n i : ℕ) (k : Multiset ℕ) : ℕ :=
  if i = 0 then (k.count i).uniformBell n
  else if i = n then (k.count i).uniformBell n
  else (k.count i).factorial * (k.count i).uniformBell i * (k.count i).uniformBell (n - i)

private lemma factorial_mul_uniformBell_mul_choose (k : ℕ) {j : ℕ} (hj : j ≠ 0) :
    k.factorial * uniformBell k j * choose (k * j + j) (k * j) =
      (k + 1).factorial * uniformBell (k + 1) j := by
  apply Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.factorial_pos j) (k + 1))
  calc
    _ = choose (k * j + j) (k * j) * (uniformBell k j * j.factorial ^ k * k.factorial) *
          j.factorial := by
      rw [pow_succ]
      ring
    _ = ((k + 1) * j)! := by
      rw [Nat.uniformBell_mul_eq k hj]
      simpa [Nat.succ_mul] using
        Nat.choose_mul_factorial_mul_factorial (show k * j ≤ k * j + j by lia)
    _ = _ := by
      rw [← Nat.uniformBell_mul_eq (k + 1) hj]
      ring

private lemma sum_choose_mul_choose {m n u v : ℕ} (h : u + v = m + n) :
    ∑ w ∈ (antidiagonal m ×ˢ antidiagonal n).filter
        (fun w ↦ (w.1.1 + w.2.1, w.1.2 + w.2.2) = (u, v)),
      u.choose w.1.1 * v.choose w.1.2 = (m + n).choose m := by
  simp only [Prod.mk.injEq]
  rw [Finset.sum_filter, Finset.sum_product, ← h, Nat.add_choose_eq]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' : z.1 + z.2 = m := Finset.mem_antidiagonal.mp hz
  rw [Finset.sum_eq_single (u - z.1, v - z.2)]
  · by_cases h₁ : z.1 ≤ u <;> by_cases h₂ : z.2 ≤ v <;>
      simp [Nat.choose_eq_zero_of_lt, Nat.lt_of_not_ge, h₁, h₂]
  · intro w _ hne
    refine ite_eq_right fun hcond ↦ hne ?_
    ext <;> lia
  · intro hnot
    by_cases h₁ : z.1 ≤ u <;> by_cases h₂ : z.2 ≤ v
    · exact (hnot (Finset.mem_antidiagonal.mpr (by lia))).elim
    all_goals simp [Nat.choose_eq_zero_of_lt, Nat.lt_of_not_ge, h₁, h₂]

/-- A multiset of `m` indices at most `n` has sum at most `m * n`. -/
private lemma sum_count_mul_le {m n : ℕ} {k : Sym ℕ m}
    (hk : k ∈ (Finset.range (n + 1)).sym m) :
    (Finset.range (n + 1)).sum (fun i ↦ Multiset.count i k * i) ≤ m * n := by
  suffices h : ∀ i ∈ Finset.range (n + 1), Multiset.count i k * i ≤ Multiset.count i k * n by
    exact le_trans (Finset.sum_le_sum h) (by rw [← Finset.sum_mul, Finset.sum_count_of_mem_sym hk])
  exact fun i hi ↦ Nat.mul_le_mul_left _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

private lemma sum_count_mul_sub {m n : ℕ} {k : Sym ℕ m}
    (hk : k ∈ (Finset.range (n + 1)).sym m) :
    (Finset.range (n + 1)).sum (fun i ↦ Multiset.count i k * (n - i)) =
      m * n - (Finset.range (n + 1)).sum (fun i ↦ Multiset.count i k * i) := by
  suffices h : ((Finset.range (n + 1)).sum (fun i ↦ Multiset.count i k * (n - i)) +
      (Finset.range (n + 1)).sum (fun i ↦ Multiset.count i k * i)) = m * n by
    rw [← h, Nat.add_sub_cancel]
  simp_rw [← Finset.sum_add_distrib, ← mul_add]
  have hn : ∀ i ∈ Finset.range (n + 1), Multiset.count i k * (n - i + i) =
      Multiset.count i k * n := fun i hi ↦ by
    rw [Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  rw [Finset.sum_congr rfl hn, ← Finset.sum_mul, Finset.sum_count_of_mem_sym hk]

variable {A : Type*} [CommRing A] {I : Ideal A} {f : ℕ → A → A}

section SingleElement

variable {x : A} (hzero : f 0 x = 1)
  (hmul : ∀ m n, f m x * f n x = (choose (m + n) m : A) * f (m + n) x)

include hzero hmul

/-- The product axiom at one element, for a finite product. -/
private lemma prod_eq_multinomial_mul {ι : Type*} (s : Finset ι) (n : ι → ℕ) :
    (∏ i ∈ s, f (n i) x) = (multinomial s n : A) * f (s.sum n) x := by
  classical
  induction s using Finset.induction with
  | empty => simp [hzero]
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, ← mul_assoc, mul_comm (f (n a) x), mul_assoc, hmul,
        ← Finset.sum_insert ha, ← mul_assoc, multinomial_insert ha, mul_comm (choose _ _),
        Nat.cast_mul, Finset.sum_insert ha]

/-- The product axiom at one element, for a power. -/
private lemma pow_eq_uniformBell_mul {j k : ℕ} (hj : j ≠ 0) :
    (f j x) ^ k = ((k.factorial * uniformBell k j : ℕ) : A) * f (k * j) x := by
  induction k with
  | zero => simp [hzero, Nat.uniformBell_zero_left]
  | succ k ih =>
      rw [pow_succ, ih, mul_assoc, hmul (k * j) j, ← mul_assoc, ← Nat.cast_mul,
        factorial_mul_uniformBell_mul_choose k hj, Nat.succ_mul]

end SingleElement

/-- The product axiom at `x` and at `y` gives the product axiom at `x + y`. -/
private lemma mul_add_eq_choose_mul {x y : A} (hx : x ∈ I) (hy : y ∈ I)
    (hadd : ∀ {n x y}, x ∈ I → y ∈ I →
      f n (x + y) = (antidiagonal n).sum (fun k ↦ f k.1 x * f k.2 y))
    (hmulx : ∀ m n, f m x * f n x = (choose (m + n) m : A) * f (m + n) x)
    (hmuly : ∀ m n, f m y * f n y = (choose (m + n) m : A) * f (m + n) y) (m n : ℕ) :
    f m (x + y) * f n (x + y) = (choose (m + n) m : A) * f (m + n) (x + y) := by
  simp only [hadd hx hy, Finset.sum_mul_sum, ← Finset.sum_product']
  have hs : ∀ z ∈ antidiagonal m ×ˢ antidiagonal n,
      (z.1.1 + z.2.1, z.1.2 + z.2.2) ∈ antidiagonal (m + n) := by
    intro z h
    simp only [Finset.mem_antidiagonal, Finset.mem_product] at h ⊢
    lia
  rw [← Finset.sum_fiberwise_of_maps_to hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨u, v⟩ h ↦ ?_
  rw [← sum_choose_mul_choose (Finset.mem_antidiagonal.mp h), Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ⟨⟨i, j⟩, ⟨k, l⟩⟩ hw ↦ ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ (Finset.mem_filter.mp hw).2
  rw [mul_mul_mul_comm, hmulx, hmuly, Nat.cast_mul]
  ring

section Composition

variable (hzero : ∀ {x}, x ∈ I → f 0 x = 1)
  (hmem : ∀ {n x}, n ≠ 0 → x ∈ I → f n x ∈ I)
  (hadd : ∀ {n x y}, x ∈ I → y ∈ I →
    f n (x + y) = (antidiagonal n).sum (fun k ↦ f k.1 x * f k.2 y))
  (hmul : ∀ {n a x}, x ∈ I → f n (a * x) = a ^ n * f n x)
  {m n : ℕ} (hn : n ≠ 0) {a b : A} (ha : a ∈ I) (hb : b ∈ I)
  (ha_mul : ∀ m n, f m a * f n a = (choose (m + n) m : A) * f (m + n) a)
  (ha_comp : ∀ {m n}, n ≠ 0 → f m (f n a) = (uniformBell m n : A) * f (m * n) a)
  (hb_mul : ∀ m n, f m b * f n b = (choose (m + n) m : A) * f (m + n) b)
  (hb_comp : ∀ {m n}, n ≠ 0 → f m (f n b) = (uniformBell m n : A) * f (m * n) b)

include hzero hmem hmul hn ha hb ha_mul ha_comp hb_comp in
/-- The expansion of `f (count i k) (f i a * f (n - i) b)`. -/
private lemma apply_mul_eq_compCoeff_mul (k : Multiset ℕ) {i : ℕ} (hi : i ≤ n) :
    f (k.count i) (f i a * f (n - i) b) =
      compCoeff n i k * f (k.count i * i) a * f (k.count i * (n - i)) b := by
  simp only [compCoeff]
  by_cases hi2 : i = n
  · rw [hi2, Nat.sub_self, ite_eq_right hn, ite_eq_left rfl, hzero hb, mul_one, ha_comp hn]
    simp [hzero hb]
  by_cases hi1 : i = 0
  · rw [hi1, hzero ha, one_mul, Nat.sub_zero, hb_comp hn]
    simp [hzero ha]
  have hni : n - i ≠ 0 := by lia
  rw [ite_eq_right hi1, ite_eq_right hi2, hmul (hmem hni hb),
    pow_eq_uniformBell_mul (hzero ha) ha_mul hi1, hb_comp hni]
  simp only [Nat.cast_mul]
  ring

/-- The coefficient of `γ_p(a) γ_{mn-p}(b)` in `γₘ(γₙ(a + b))`. -/
private def compSum (m n p : ℕ) : ℕ :=
  ∑ k ∈ ((Finset.range (n + 1)).sym m).filter
      (fun l : Sym ℕ m ↦ (Finset.range (n + 1)).sum (fun i ↦ Multiset.count i ↑l * i) = p),
    (∏ i ∈ Finset.range (n + 1), compCoeff n i ↑k) *
      multinomial (Finset.range (n + 1)) (fun i ↦ Multiset.count i ↑k * i) *
      multinomial (Finset.range (n + 1)) (fun i ↦ Multiset.count i ↑k * (n - i))

include hzero hmem hadd hmul hn ha hb ha_mul ha_comp hb_mul hb_comp in
/-- The expansion of `f m (f n (a + b))` if `f` satisfies the axioms at `a` and at `b`. -/
private lemma apply_apply_add_eq_sum :
    f m (f n (a + b)) =
      ∑ p ∈ Finset.range (m * n + 1), (compSum m n p : A) * f p a * f (m * n - p) b := by
  rw [hadd ha hb, Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j ↦ f i a * f j b),
    DividedPowers.dpow_sum' (I := I.toAddSubmonoid) (dpow := f) (dpow_zero := hzero)
      (dpow_add := hadd)
      (dpow_eval_zero := fun {q} hq ↦ by
        simpa [zero_pow hq] using hmul (n := q) (a := 0) (x := 0) I.zero_mem)
      (hx := fun i _ ↦ by
        by_cases hi0 : i = 0
        · rw [hi0, hzero ha, Nat.sub_zero, one_mul]
          exact hmem hn hb
        · exact I.mul_mem_right _ (hmem hi0 ha)),
    ← Finset.sum_fiberwise_of_maps_to fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (sum_count_mul_le hk))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [compSum, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk', rfl⟩ := Finset.mem_filter.mp hk
  rw [Finset.prod_congr rfl fun i hi ↦ apply_mul_eq_compCoeff_mul hzero hmem hmul hn ha hb ha_mul
      ha_comp hb_comp k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_eq_multinomial_mul (hzero ha) ha_mul,
    prod_eq_multinomial_mul (hzero hb) hb_mul, sum_count_mul_sub hk']
  push_cast
  ring

end Composition

open scoped Classical in
private lemma dpow_eq_C_mul_pow (n : ℕ) (x : ℚ[X]) :
    (RatAlgebra.dividedPowers (⊤ : Ideal ℚ[X])).dpow n x = C (n.factorial : ℚ)⁻¹ * x ^ n := by
  rw [← (RatAlgebra.dividedPowers ⊤).factorial_mul_dpow_eq_pow (n := n)
    (Submodule.mem_top (x := x)), ← mul_assoc, ← C_eq_natCast, ← C_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), C_1, one_mul]

open scoped Classical in
private lemma eq_of_natCast_mul_dpow_eq_sum {N p b : ℕ} (hp : p ≤ N) (c : ℕ → ℕ)
    (h : (b : ℚ[X]) * (RatAlgebra.dividedPowers ⊤).dpow N (X + 1) =
      ∑ q ∈ Finset.range (N + 1), (c q : ℚ[X]) * (RatAlgebra.dividedPowers ⊤).dpow q X *
        (RatAlgebra.dividedPowers ⊤).dpow (N - q) 1) : b = c p := by
  have hc := congrArg (Polynomial.coeff · p) h
  simp only [dpow_eq_C_mul_pow, ← C_eq_natCast, one_pow, mul_one, mul_assoc, X_pow_mul_C,
    finsetSum_coeff, coeff_C_mul, coeff_X_add_one_pow, coeff_X_pow] at hc
  rw [Finset.sum_eq_single p (fun q _ hq ↦ by simp [hq.symm])
    (fun hq ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hp)) hq),
    ite_eq_left rfl, Nat.cast_choose ℚ hp] at hc
  have := N.factorial_ne_zero
  have := p.factorial_ne_zero
  have := (N - p).factorial_ne_zero
  field_simp at hc
  exact_mod_cast hc

open scoped Classical in
/-- The coefficients of `γₘ(γₙ(a + b))` are `uniformBell m n`. -/
private lemma uniformBell_eq_compSum {m n p : ℕ} (hn : n ≠ 0) (hp : p ≤ m * n) :
    uniformBell m n = compSum m n p := by
  let γ : DividedPowers (⊤ : Ideal ℚ[X]) := RatAlgebra.dividedPowers ⊤
  have h (x : ℚ[X]) : x ∈ (⊤ : Ideal ℚ[X]) := Submodule.mem_top
  refine eq_of_natCast_mul_dpow_eq_sum hp (compSum m n) ((γ.dpow_comp hn (h _)).symm.trans ?_)
  exact apply_apply_add_eq_sum γ.dpow_zero γ.dpow_mem γ.dpow_add γ.dpow_mul hn (h X) (h 1)
    (fun _ _ ↦ γ.mul_dpow (h _)) (fun hq ↦ γ.dpow_comp hq (h _))
    (fun _ _ ↦ γ.mul_dpow (h _)) (fun hq ↦ γ.dpow_comp hq (h _))

section Span

variable {S : Set A} (hS : I = Ideal.span S)
  (dpow_zero : ∀ {x : A}, x ∈ I → f 0 x = 1)
  (dpow_mem : ∀ {n : ℕ} {x : A}, n ≠ 0 → x ∈ I → f n x ∈ I)
  (dpow_add : ∀ {n : ℕ} {x y : A}, x ∈ I → y ∈ I →
    f n (x + y) = (antidiagonal n).sum fun k ↦ f k.1 x * f k.2 y)
  (dpow_mul : ∀ {n : ℕ} {a x : A}, x ∈ I → f n (a * x) = a ^ n * f n x)
  (mul_dpow : ∀ {m n : ℕ} {x : A}, x ∈ S →
    f m x * f n x = (choose (m + n) m : A) * f (m + n) x)

include dpow_zero dpow_mul in
private lemma apply_zero (n : ℕ) : f n 0 = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · simp [hn, dpow_zero I.zero_mem]
  · simpa [hn] using dpow_mul (n := n) (a := 0) (x := 0) I.zero_mem

include hS dpow_zero dpow_add dpow_mul mul_dpow

/-- The product axiom on generators gives the product axiom on the ideal. -/
private lemma mul_eq_choose_mul_of_mem {x : A} (hx : x ∈ I) (m n : ℕ) :
    f m x * f n x = (choose (m + n) m : A) * f (m + n) x := by
  have h0 := apply_zero dpow_zero dpow_mul
  subst hS
  induction hx using Submodule.span_induction generalizing m n with
  | mem x hx => exact mul_dpow hx
  | zero => by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [h0, hm, hn]
  | add x y hx hy ihx ihy => exact mul_add_eq_choose_mul hx hy dpow_add ihx ihy m n
  | smul a x hx ih =>
      rw [smul_eq_mul, dpow_mul hx, dpow_mul hx, dpow_mul hx, mul_mul_mul_comm, ih]
      ring

include dpow_mem

/-- The composition axiom on generators gives the composition axiom on the ideal. -/
private lemma apply_apply_eq_uniformBell_mul_of_mem
    (dpow_comp : ∀ {m n : ℕ} {x : A}, n ≠ 0 → x ∈ S →
      f m (f n x) = (uniformBell m n : A) * f (m * n) x)
    {x : A} (hx : x ∈ I) (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    f m (f n x) = (uniformBell m n : A) * f (m * n) x := by
  have h0 := apply_zero dpow_zero dpow_mul
  have hmul {x : A} (hx : x ∈ I) :=
    mul_eq_choose_mul_of_mem hS dpow_zero dpow_add dpow_mul mul_dpow hx
  subst hS
  induction hx using Submodule.span_induction generalizing m n with
  | mem x hx => exact dpow_comp hn hx
  | zero =>
      by_cases hm : m = 0
      · simp [h0, hn, hm, Nat.uniformBell_zero_left]
      · simp [h0, hn, hm]
  | add x y hx hy ihx ihy =>
      rw [apply_apply_add_eq_sum dpow_zero dpow_mem dpow_add dpow_mul hn hx hy (hmul hx)
        (fun hq ↦ ihx _ hq) (hmul hy) (fun hq ↦ ihy _ hq), dpow_add hx hy,
        Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j ↦ f i x * f j y), Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [← uniformBell_eq_compSum hn (Nat.le_of_lt_succ (Finset.mem_range.mp hp)), mul_assoc]
  | smul a x hx ih =>
      rw [smul_eq_mul, dpow_mul hx, dpow_mul (dpow_mem hn hx), ih m hn, dpow_mul hx, ← pow_mul,
        Nat.mul_comm n m]
      ring

end Span

/-- The product and composition axioms for divided powers need only be checked on generators of the
ideal if the other axioms hold on the ideal. -/
@[stacks 07GP]
theorem exists_dividedPowers_of_axioms_on_generators
    {A : Type*} [CommRing A] (I : Ideal A) (dpow : ℕ → A → A) (S : Set A)
    (hS : I = Ideal.span S)
    (dpow_zero : ∀ {x : A}, x ∈ I → dpow 0 x = 1)
    (dpow_one : ∀ {x : A}, x ∈ I → dpow 1 x = x)
    (dpow_mem : ∀ {n : ℕ} {x : A}, n ≠ 0 → x ∈ I → dpow n x ∈ I)
    (dpow_add : ∀ {n : ℕ} {x y : A}, x ∈ I → y ∈ I →
      dpow n (x + y) = (antidiagonal n).sum fun k ↦ dpow k.1 x * dpow k.2 y)
    (dpow_mul : ∀ {n : ℕ} {a x : A}, x ∈ I →
      dpow n (a * x) = a ^ n * dpow n x)
    (mul_dpow_on_generators : ∀ {m n : ℕ} {x : A}, x ∈ S →
      dpow m x * dpow n x = (choose (m + n) m : A) * dpow (m + n) x)
    (dpow_comp_on_generators : ∀ {m n : ℕ} {x : A}, n ≠ 0 → x ∈ S →
      dpow m (dpow n x) = (uniformBell m n : A) * dpow (m * n) x) :
    ∃ hI : DividedPowers I, ∀ (n : ℕ) {x : A}, x ∈ I → hI.dpow n x = dpow n x := by
  classical
  let γ : DividedPowers I :=
    { dpow n x := if x ∈ I then dpow n x else 0
      dpow_null hx := by simp [hx]
      dpow_zero hx := by simp [hx, dpow_zero hx]
      dpow_one hx := by simp [hx, dpow_one hx]
      dpow_mem hn hx := by simp [hx, dpow_mem hn hx]
      dpow_add hx hy := by simpa [I.add_mem hx hy, hx, hy] using dpow_add hx hy
      dpow_mul {n a x} hx := by simpa [hx, I.mul_mem_left a hx] using dpow_mul hx
      mul_dpow {m n x} hx := by
        simpa [hx] using mul_eq_choose_mul_of_mem hS dpow_zero dpow_add dpow_mul
          mul_dpow_on_generators hx m n
      dpow_comp {m n x} hn hx := by
        simpa [hx, dpow_mem hn hx] using apply_apply_eq_uniformBell_mul_of_mem hS dpow_zero
          dpow_mem dpow_add dpow_mul mul_dpow_on_generators dpow_comp_on_generators hx m hn }
  exact ⟨γ, fun n _ hx ↦ by simp [γ, hx]⟩

end AxiomsOnGenerators

section TwoIdeals

add_to_stacks 07GQ "part (1)" DividedPowers.coincide_on_smul

variable {A : Type*} [CommRing A] {I J : Ideal A} (γ : DividedPowers I) (δ : DividedPowers J)

private lemma coeff_exp (n : ℕ) (x : A) : PowerSeries.coeff n (γ.exp x) = γ.dpow n x := by
  simp [exp]

private lemma exp_zero : γ.exp 0 = 1 := by
  ext n
  by_cases hn : n = 0
  · simp [coeff_exp, hn, γ.dpow_zero I.zero_mem]
  · simp [coeff_exp, hn, γ.dpow_eval_zero, PowerSeries.coeff_one]

private lemma exp_mul {x : A} (a : A) (hx : x ∈ I) :
    γ.exp (a * x) = PowerSeries.rescale a (γ.exp x) := by
  ext n
  rw [PowerSeries.coeff_rescale, coeff_exp, coeff_exp, γ.dpow_mul hx]

/-- The exponential on `I + J` glued from those on `I` and on `J`. -/
private noncomputable def gluedExp (z : A) : PowerSeries A :=
  open scoped Classical in
  if h : ∃ p : A × A, p.1 ∈ I ∧ p.2 ∈ J ∧ p.1 + p.2 = z then
    γ.exp h.choose.1 * δ.exp h.choose.2 else 0

variable {γ δ} (h : ∀ (n : ℕ) {x : A}, x ∈ I ⊓ J → γ.dpow n x = δ.dpow n x)

include h

/-- If `γ` and `δ` agree on `I ⊓ J`, then `γ.exp x * δ.exp y` depends only on `x + y`. -/
private lemma exp_mul_exp_eq_of_add_eq {x x' y y' : A} (hx : x ∈ I) (hx' : x' ∈ I)
    (hy : y ∈ J) (hy' : y' ∈ J) (he : x + y = x' + y') :
    γ.exp x * δ.exp y = γ.exp x' * δ.exp y' := by
  have hwI : x - x' ∈ I := I.sub_mem hx hx'
  have he' : x - x' = y' - y := by linear_combination he
  have hwJ : x - x' ∈ J := he' ▸ J.sub_mem hy' hy
  have hw : γ.exp (x - x') = δ.exp (x - x') := by
    ext m
    rw [coeff_exp, coeff_exp, h m ⟨hwI, hwJ⟩]
  rw [← add_sub_cancel x' x, ← add_sub_cancel y y', γ.exp_add hx' hwI, ← he', δ.exp_add hy hwJ,
    hw, mul_assoc, mul_comm (δ.exp (x - x'))]

private lemma gluedExp_add {x y : A} (hx : x ∈ I) (hy : y ∈ J) :
    gluedExp γ δ (x + y) = γ.exp x * δ.exp y := by
  have he : ∃ p : A × A, p.1 ∈ I ∧ p.2 ∈ J ∧ p.1 + p.2 = x + y := ⟨(x, y), hx, hy, rfl⟩
  rw [gluedExp, dite_eq_left he]
  exact exp_mul_exp_eq_of_add_eq h he.choose_spec.1 hx he.choose_spec.2.1 hy he.choose_spec.2.2

private lemma gluedExp_of_mem_left {x : A} (hx : x ∈ I) : gluedExp γ δ x = γ.exp x := by
  simpa [exp_zero] using gluedExp_add h hx J.zero_mem

private lemma gluedExp_of_mem_right {x : A} (hx : x ∈ J) : gluedExp γ δ x = δ.exp x := by
  simpa [exp_zero] using gluedExp_add h I.zero_mem hx

private lemma gluedExp_add_of_mem {x y : A} (hx : x ∈ I + J) (hy : y ∈ I + J) :
    gluedExp γ δ (x + y) = gluedExp γ δ x * gluedExp γ δ y := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp hy
  rw [add_add_add_comm, gluedExp_add h (I.add_mem ha hc) (J.add_mem hb hd), gluedExp_add h ha hb,
    gluedExp_add h hc hd, γ.exp_add ha hc, δ.exp_add hb hd, mul_mul_mul_comm]

private lemma gluedExp_mul {x : A} (a : A) (hx : x ∈ I + J) :
    gluedExp γ δ (a * x) = PowerSeries.rescale a (gluedExp γ δ x) := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  rw [mul_add, gluedExp_add h (I.mul_mem_left a hu) (J.mul_mem_left a hv), gluedExp_add h hu hv,
    exp_mul γ a hu, exp_mul δ a hv, map_mul]

private lemma coeff_gluedExp_mem {n : ℕ} (hn : n ≠ 0) {x : A} (hx : x ∈ I + J) :
    PowerSeries.coeff n (gluedExp γ δ x) ∈ I + J := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [gluedExp_add h ha hb, PowerSeries.coeff_mul]
  refine (I + J).sum_mem fun k hk ↦ ?_
  have hsum := Finset.mem_antidiagonal.mp hk
  rw [coeff_exp, coeff_exp]
  by_cases hk0 : k.1 = 0
  · exact (I + J).mul_mem_left _ (Submodule.mem_sup_right (δ.dpow_mem (by lia) hb))
  · exact (I + J).mul_mem_right _ (Submodule.mem_sup_left (γ.dpow_mem hk0 ha))

private lemma coeff_zero_gluedExp {x : A} (hx : x ∈ I + J) :
    PowerSeries.coeff 0 (gluedExp γ δ x) = 1 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  simp [gluedExp_add h ha hb, PowerSeries.coeff_mul, coeff_exp, γ.dpow_zero ha, δ.dpow_zero hb]

private lemma coeff_one_gluedExp {x : A} (hx : x ∈ I + J) :
    PowerSeries.coeff 1 (gluedExp γ δ x) = x := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  simp [gluedExp_add h ha hb, PowerSeries.coeff_mul, coeff_exp, Finset.Nat.antidiagonal_succ,
    γ.dpow_zero ha, γ.dpow_one ha, δ.dpow_zero hb, δ.dpow_one hb, add_comm]

private lemma exists_dividedPowers_add : ∃ ε : DividedPowers (I + J),
    (∀ (n : ℕ) {x : A}, x ∈ I → ε.dpow n x = γ.dpow n x) ∧
      ∀ (n : ℕ) {x : A}, x ∈ J → ε.dpow n x = δ.dpow n x := by
  have hS : I + J = Ideal.span ((I : Set A) ∪ (J : Set A)) := by
    rw [Ideal.span_union, Ideal.span_eq, Ideal.span_eq, Ideal.add_eq_sup]
  let f (n : ℕ) (x : A) : A := PowerSeries.coeff n (gluedExp γ δ x)
  have hI {n : ℕ} {x : A} (hx : x ∈ I) : f n x = γ.dpow n x := by
    simp only [f, gluedExp_of_mem_left h hx, coeff_exp]
  have hJ {n : ℕ} {x : A} (hx : x ∈ J) : f n x = δ.dpow n x := by
    simp only [f, gluedExp_of_mem_right h hx, coeff_exp]
  obtain ⟨ε, hε⟩ := exists_dividedPowers_of_axioms_on_generators (I + J) f _ hS
    (coeff_zero_gluedExp h) (coeff_one_gluedExp h) (fun hn hx ↦ coeff_gluedExp_mem h hn hx)
    (fun hx hy ↦ by simp only [f, gluedExp_add_of_mem h hx hy, PowerSeries.coeff_mul])
    (fun hx ↦ by simp only [f, gluedExp_mul h _ hx, PowerSeries.coeff_rescale])
    (by
      rintro m n x (hx | hx)
      · simpa only [hI hx] using γ.mul_dpow hx
      · simpa only [hJ hx] using δ.mul_dpow hx)
    (by
      rintro m n x hn (hx | hx)
      · simpa only [hI hx, hI (γ.dpow_mem hn hx)] using γ.dpow_comp hn hx
      · simpa only [hJ hx, hJ (δ.dpow_mem hn hx)] using δ.dpow_comp hn hx)
  exact ⟨ε, fun n _ hx ↦ (hε n (Submodule.mem_sup_left hx)).trans (hI hx),
    fun n _ hx ↦ (hε n (Submodule.mem_sup_right hx)).trans (hJ hx)⟩

omit h in
/-- Divided powers on `I` and `J` that agree on `I ⊓ J` extend uniquely to `I + J`. -/
@[stacks 07GQ "part (2)"]
lemma existsUnique_on_ideal_add {A : Type*} [CommRing A] {I J : Ideal A}
    (γ : DividedPowers I)
    (δ : DividedPowers J)
    (h : ∀ (n : ℕ) {x : A}, x ∈ I ⊓ J → γ.dpow n x = δ.dpow n x) :
    ∃! ε : DividedPowers (I + J),
      (∀ (n : ℕ) {x : A}, x ∈ I → ε.dpow n x = γ.dpow n x) ∧
        (∀ (n : ℕ) {x : A}, x ∈ J → ε.dpow n x = δ.dpow n x) := by
  obtain ⟨ε, hI, hJ⟩ := exists_dividedPowers_add h
  refine ⟨ε, ⟨hI, hJ⟩, fun ε' hε' ↦ DividedPowers.ext ε' ε fun n x hx ↦ ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [ε'.dpow_add (Submodule.mem_sup_left ha) (Submodule.mem_sup_right hb),
    ε.dpow_add (Submodule.mem_sup_left ha) (Submodule.mem_sup_right hb)]
  simp_rw [hε'.1 _ ha, hε'.2 _ hb, hI _ ha, hJ _ hb]

end TwoIdeals

end DividedPowers
