/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/Extend/Existence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.RingHom.Flat
public import Preliminaries.DividedPowerAlgebra.Criteria
public import Preliminaries.DividedPowerAlgebra.Ring.Basic

/-!
# Extending divided powers along a ring map

A divided power structure `γ` on an ideal `I` of `A` extends along `f : A → B` if the ideal
`I.map f` has a divided power structure for which `f` is a divided power morphism. It does if
`I.map f = 0`, if `I` is principal, and if `f` is flat.

## Main definitions

* `DividedPowers.Extends`: a divided power structure extends along a ring homomorphism.
* `DividedPowers.DividedPowerRing.extendedDividedPowersOfMapEqBotOrIsPrincipalOrFlat`: an
  extension in the three cases above.

## Main results

* `DividedPowers.DividedPowerRing.dividedPowers_extends_of_map_eq_bot_or_isPrincipal_or_flat`:
  an extension exists in the three cases above.

## References

* [Stacks Project, Tag 07H0](https://stacks.math.columbia.edu/tag/07H0)
* [Stacks Project, Tag 07H1](https://stacks.math.columbia.edu/tag/07H1)
-/

@[expose] public section

namespace DividedPowers

/-- A divided power structure `γ` on `I` extends along `f : A →+* B` if the extended ideal
`I.map f` admits a divided power structure making `f` a divided power morphism. It is an `abbrev`
so that an extension can be given and used as a pair. -/
@[stacks 07H0]
abbrev Extends
    {A B : Type*} [CommSemiring A] [CommSemiring B] {I : Ideal A}
    (γ : DividedPowers I) (f : A →+* B) : Prop :=
  ∃ δ : DividedPowers (I.map f), IsDPMorphism γ δ f

section Existence

universe u v

variable {R S : Type*} [CommRing R] [CommRing S] {I : Ideal R} (γ : DividedPowers I) (f : R →+* S)

/-- The power series `∑ₙ bⁿ f(γₙ(x)) Tⁿ`, the exponential of `b f(x)`. -/
private noncomputable def expTerm (x : R) (b : S) : PowerSeries S :=
  PowerSeries.rescale b ((γ.exp x).map f)

private lemma coeff_expTerm (x : R) (b : S) (n : ℕ) :
    PowerSeries.coeff n (expTerm γ f x b) = b ^ n * f (γ.dpow n x) := by
  simp [expTerm, DividedPowers.exp]

private lemma expTerm_add_right {x : R} (hx : x ∈ I) (b c : S) :
    expTerm γ f x (b + c) = expTerm γ f x b * expTerm γ f x c := by
  ext n
  simp only [PowerSeries.coeff_mul, coeff_expTerm, (Commute.all b c).add_pow' n, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have h := congrArg f (γ.mul_dpow (m := k.1) (n := k.2) hx)
  rw [map_mul, map_mul, map_natCast, Finset.mem_antidiagonal.mp hk] at h
  rw [nsmul_eq_mul]
  linear_combination -(b ^ k.1 * c ^ k.2) * h

private lemma expTerm_zero_right {x : R} (hx : x ∈ I) : expTerm γ f x 0 = 1 := by
  ext n
  by_cases hn : n = 0 <;> simp [coeff_expTerm, PowerSeries.coeff_one, hn, γ.dpow_zero hx]

private lemma expTerm_sum_right {ι : Type*} {x : R} (hx : x ∈ I) (s : Finset ι) (c : ι → S) :
    expTerm γ f x (∑ j ∈ s, c j) = ∏ j ∈ s, expTerm γ f x (c j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expTerm_zero_right γ f hx]
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs, Finset.prod_insert hjs, expTerm_add_right γ f hx, ih]

private lemma expTerm_zero_left (b : S) : expTerm γ f 0 b = 1 := by
  ext n
  by_cases hn : n = 0 <;>
    simp [coeff_expTerm, PowerSeries.coeff_one, hn, γ.dpow_zero I.zero_mem, γ.dpow_eval_zero]

private lemma expTerm_sum_left {ι : Type*} (s : Finset ι) (a : ι → R) (ha : ∀ i, a i ∈ I)
    (b : S) : expTerm γ f (∑ i ∈ s, a i) b = ∏ i ∈ s, expTerm γ f (a i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expTerm_zero_left γ f b]
  | insert i s his ih =>
    rw [Finset.sum_insert his, Finset.prod_insert his, ← ih, expTerm, expTerm, expTerm,
      γ.exp_add (ha i) (I.sum_mem fun j _ ↦ ha j), map_mul, map_mul]

private lemma expTerm_mul_left {x : R} (hx : x ∈ I) (a : R) (b : S) :
    expTerm γ f (a * x) b = expTerm γ f x (f a * b) := by
  ext n
  simp only [coeff_expTerm, γ.dpow_mul hx, map_mul, map_pow, mul_pow]
  ring

/-- The element `∑ bₓ f(x)` of `I.map f` given by coefficients `bₓ`. It is an `abbrev` so that the
lemmas on linear combinations apply. -/
private noncomputable abbrev imageComb : (I →₀ S) →ₗ[S] S :=
  Finsupp.linearCombination S fun x : I ↦ f x

/-- The product of the exponentials of the terms of `∑ bₓ f(x)`. -/
private noncomputable def combExp (p : I →₀ S) : PowerSeries S :=
  p.prod fun x b ↦ expTerm γ f x b

private lemma combExp_add (p q : I →₀ S) :
    combExp γ f (p + q) = combExp γ f p * combExp γ f q :=
  Finsupp.prod_add_index' (fun x ↦ expTerm_zero_right γ f x.property)
    fun x ↦ expTerm_add_right γ f x.property

private lemma combExp_single (x : I) (b : S) :
    combExp γ f (Finsupp.single x b) = expTerm γ f x b :=
  Finsupp.prod_single_index (expTerm_zero_right γ f x.property)

private lemma combExp_smul (a : S) (p : I →₀ S) :
    combExp γ f (a • p) = PowerSeries.rescale a (combExp γ f p) := by
  induction p using Finsupp.induction_linear with
  | zero => simp [combExp]
  | add p q hp hq => rw [smul_add, combExp_add, hp, hq, combExp_add, map_mul]
  | single x b =>
      ext n
      simp only [Finsupp.smul_single, combExp_single, PowerSeries.coeff_rescale, coeff_expTerm,
        smul_eq_mul, mul_pow, mul_assoc]

private lemma coeff_zero_combExp (p : I →₀ S) : PowerSeries.coeff 0 (combExp γ f p) = 1 := by
  induction p using Finsupp.induction_linear with
  | zero => simp [combExp]
  | add p q hp hq => simp [combExp_add, PowerSeries.coeff_mul, hp, hq]
  | single x b => simp [combExp_single, coeff_expTerm, γ.dpow_zero x.property]

private lemma coeff_one_combExp (p : I →₀ S) :
    PowerSeries.coeff 1 (combExp γ f p) = imageComb f p := by
  induction p using Finsupp.induction_linear with
  | zero => simp [combExp]
  | add p q hp hq =>
      simp [combExp_add, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, coeff_zero_combExp,
        hp, hq, add_comm]
  | single x b => simp [combExp_single, coeff_expTerm, γ.dpow_one x.property]

private lemma coeff_combExp_mem (p : I →₀ S) {n : ℕ} (hn : n ≠ 0) :
    PowerSeries.coeff n (combExp γ f p) ∈ I.map f := by
  induction p using Finsupp.induction_linear generalizing n with
  | zero => simp [combExp, PowerSeries.coeff_one, hn]
  | add p q hp hq =>
      rw [combExp_add, PowerSeries.coeff_mul]
      refine (I.map f).sum_mem fun k hk ↦ ?_
      have hk' : k.1 + k.2 = n := Finset.mem_antidiagonal.mp hk
      by_cases h₁ : k.1 = 0
      · exact (I.map f).mul_mem_left _ (hq (by lia))
      · exact (I.map f).mul_mem_right _ (hp h₁)
  | single x b =>
      rw [combExp_single, coeff_expTerm]
      exact (I.map f).mul_mem_left _ (Ideal.mem_map_of_mem f (γ.dpow_mem hn x.property))

private lemma map_eq_span_range : I.map f = Ideal.span (Set.range fun x : I ↦ f x) :=
  congrArg Ideal.span (Set.image_eq_range f I)

private lemma exists_imageComb_eq {y : S} (hy : y ∈ I.map f) :
    ∃ p : I →₀ S, imageComb f p = y := by
  rw [map_eq_span_range f, Ideal.span, ← Finsupp.range_linearCombination] at hy
  exact hy

/-- The coefficient of the exponential of `y ∈ I.map f`, for a chosen expression of `y`. -/
private noncomputable def extendedDpow (n : ℕ) (y : S) : S :=
  open scoped Classical in
  if h : ∃ p : I →₀ S, imageComb f p = y then PowerSeries.coeff n (combExp γ f h.choose) else 0

variable {γ f}

private lemma extendedDpow_imageComb
    (h : ∀ p : I →₀ S, imageComb f p = 0 → combExp γ f p = 1) (n : ℕ) (p : I →₀ S) :
    extendedDpow γ f n (imageComb f p) = PowerSeries.coeff n (combExp γ f p) := by
  have he : ∃ q : I →₀ S, imageComb f q = imageComb f p := ⟨p, rfl⟩
  have h1 : combExp γ f (he.choose - p) = 1 := h _ (by rw [map_sub, he.choose_spec, sub_self])
  rw [extendedDpow, dite_eq_left he, ← add_sub_cancel p he.choose, combExp_add, h1, mul_one]

private lemma extendedDpow_map
    (h : ∀ p : I →₀ S, imageComb f p = 0 → combExp γ f p = 1) (n : ℕ) {x : R} (hx : x ∈ I) :
    extendedDpow γ f n (f x) = f (γ.dpow n x) := by
  have := extendedDpow_imageComb h n (Finsupp.single ⟨x, hx⟩ 1)
  simpa [combExp_single, coeff_expTerm] using this

/-- Divided powers extend along `f` if the product of the exponentials of the terms of a relation
`∑ bₓ f(x) = 0` is `1`. -/
private lemma extends_of_combExp_eq_one
    (h : ∀ p : I →₀ S, imageComb f p = 0 → combExp γ f p = 1) : Extends γ f := by
  obtain ⟨δ, hδ⟩ := exists_dividedPowers_of_axioms_on_generators (I.map f) (extendedDpow γ f) _
    (map_eq_span_range f)
    (fun hy ↦ by
      obtain ⟨p, rfl⟩ := exists_imageComb_eq f hy
      rw [extendedDpow_imageComb h, coeff_zero_combExp])
    (fun hy ↦ by
      obtain ⟨p, rfl⟩ := exists_imageComb_eq f hy
      rw [extendedDpow_imageComb h, coeff_one_combExp])
    (fun hn hy ↦ by
      obtain ⟨p, rfl⟩ := exists_imageComb_eq f hy
      rw [extendedDpow_imageComb h]
      exact coeff_combExp_mem γ f p hn)
    (fun hy hz ↦ by
      obtain ⟨p, rfl⟩ := exists_imageComb_eq f hy
      obtain ⟨q, rfl⟩ := exists_imageComb_eq f hz
      simp only [← map_add, extendedDpow_imageComb h, combExp_add, PowerSeries.coeff_mul])
    (fun hy ↦ by
      obtain ⟨p, rfl⟩ := exists_imageComb_eq f hy
      rw [← smul_eq_mul, ← map_smul, extendedDpow_imageComb h, extendedDpow_imageComb h,
        combExp_smul, PowerSeries.coeff_rescale])
    (by
      rintro m n _ ⟨x, rfl⟩
      simp only [extendedDpow_map h _ x.property, ← map_mul, γ.mul_dpow x.property]
      rw [map_mul, map_natCast])
    (by
      rintro m n _ hn ⟨x, rfl⟩
      simp only [extendedDpow_map h _ x.property, extendedDpow_map h _ (γ.dpow_mem hn x.property),
        γ.dpow_comp hn x.property, map_mul, map_natCast])
  exact ⟨δ, le_rfl, fun {n} x hx ↦ by
    rw [hδ n (Ideal.mem_map_of_mem f hx), extendedDpow_map h n hx]⟩

variable (γ)

private lemma extends_of_map_eq_bot (h : I.map f = ⊥) : Extends γ f := by
  have h0 {x : R} (hx : x ∈ I) : f x = 0 := Ideal.mem_bot.mp (h ▸ Ideal.mem_map_of_mem f hx)
  refine extends_of_combExp_eq_one fun p _ ↦ Finset.prod_eq_one fun x _ ↦ ?_
  ext n
  by_cases hn : n = 0
  · simp [coeff_expTerm, hn, γ.dpow_zero x.property]
  · simp [coeff_expTerm, PowerSeries.coeff_one, hn, h0 (γ.dpow_mem hn x.property)]

private lemma extends_of_isPrincipal (hI : I.IsPrincipal) : Extends γ f := by
  obtain ⟨x, hx⟩ := hI
  replace hx : I = Ideal.span {x} := hx
  have hxI : x ∈ I := hx ▸ Ideal.mem_span_singleton_self x
  have hd (y : I) : ∃ d, d * x = y := Ideal.mem_span_singleton'.mp (hx ▸ y.property)
  choose d hd using hd
  refine extends_of_combExp_eq_one fun p hp ↦ ?_
  have hc : (∑ y ∈ p.support, f (d y) * p y) * f x = 0 := by
    rw [Finset.sum_mul, ← hp, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← hd y, map_mul, smul_eq_mul]
    ring
  have he : combExp γ f p = expTerm γ f x (∑ y ∈ p.support, f (d y) * p y) := by
    rw [expTerm_sum_right γ f hxI]
    refine Finset.prod_congr rfl fun y _ ↦ ?_
    rw [← expTerm_mul_left γ f hxI, hd]
  rw [he]
  ext n
  by_cases hn : n = 0
  · simp [coeff_expTerm, hn, γ.dpow_zero hxI]
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp (hx.le (γ.dpow_mem hn hxI))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [coeff_expTerm, PowerSeries.coeff_one, ite_eq_right hn, ← he, map_mul, pow_succ]
  linear_combination (∑ y ∈ p.support, f (d y) * p y) ^ m * f e * hc

private lemma extends_of_flat (hf : f.Flat) : Extends γ f := by
  let _ : Algebra R S := f.toAlgebra
  have : Module.Flat R S := hf
  refine extends_of_combExp_eq_one fun p hp ↦ ?_
  have hrel : ∑ y : p.support, (y.1 : R) • p y = 0 := by
    rw [← hp, Finsupp.linearCombination_apply, Finsupp.sum]
    refine (Finset.sum_coe_sort p.support fun y : I ↦ (y : R) • p y).trans ?_
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, smul_eq_mul, mul_comm]
  obtain ⟨k, a, c, hb, ha⟩ :=
    Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := R) (M := S) hrel
  simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra] at hb
  rw [combExp, Finsupp.prod, ← Finset.prod_attach, ← Finset.univ_eq_attach]
  simp_rw [hb, expTerm_sum_right γ f (Subtype.property _), ← expTerm_mul_left γ f
    (Subtype.property _)]
  rw [Finset.prod_comm]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [← expTerm_sum_left γ f _ _ fun i ↦ I.mul_mem_left _ i.1.property]
  simp_rw [mul_comm (a _ j), ha j, expTerm_zero_left]

/-- Divided powers extend along a ring homomorphism if the mapped ideal is zero, the source
ideal is principal, or the homomorphism is flat. -/
@[stacks 07H1 "existence"]
theorem DividedPowerRing.dividedPowers_extends_of_map_eq_bot_or_isPrincipal_or_flat
    (A : DividedPowerRing.{u}) {B : Type v} [CommRing B] (f : A →+* B)
    (h : (A.ideal.map f = ⊥) ∨ A.ideal.IsPrincipal ∨ f.Flat) :
    Extends A.dividedPowers f := by
  rcases h with h | h | h
  · exact extends_of_map_eq_bot _ h
  · exact extends_of_isPrincipal _ h
  · exact extends_of_flat _ h

/-- A chosen divided power structure extending the divided powers on `A` when the mapped ideal
is zero, the source ideal is principal, or the ring homomorphism is flat. -/
noncomputable def DividedPowerRing.extendedDividedPowersOfMapEqBotOrIsPrincipalOrFlat
    (A : DividedPowerRing.{u}) {B : Type v} [CommRing B] (f : A →+* B)
    (h : (A.ideal.map f = ⊥) ∨ A.ideal.IsPrincipal ∨ f.Flat) :
    DividedPowers (A.ideal.map f) :=
  (dividedPowers_extends_of_map_eq_bot_or_isPrincipal_or_flat A f h).choose

/-- The chosen divided powers on the mapped ideal make the ring homomorphism a divided power
morphism. -/
@[stacks 07H1 "existence"]
theorem
    DividedPowerRing.isDPMorphism_extendedDividedPowersOfMapEqBotOrIsPrincipalOrFlat
    (A : DividedPowerRing.{u}) {B : Type v} [CommRing B] (f : A →+* B)
    (h : (A.ideal.map f = ⊥) ∨ A.ideal.IsPrincipal ∨ f.Flat) :
    IsDPMorphism A.dividedPowers
      (DividedPowerRing.extendedDividedPowersOfMapEqBotOrIsPrincipalOrFlat A f h) f :=
  (dividedPowers_extends_of_map_eq_bot_or_isPrincipal_or_flat A f h).choose_spec

end Existence

end DividedPowers
