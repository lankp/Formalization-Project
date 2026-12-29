/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/UniversalHomeomorphism/Examples/PowerConditions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.FieldTheory.PrimeField
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Std.Tactic.BVDecide.Normalize.Prop
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Universal homeomorphisms: power conditions

The field theory and the combinatorial computation behind the criteria for universal
homeomorphisms of `StacksFrontier.RingTheory.UniversalHomeomorphism.Examples`.

## Main definitions

* `DCAG.UniversalHomeomorphism.FrobeniusPowerSubring.subringR`: the subring `ℤ[x ^ p ^ n, p ^ n
  x, y ^ p ^ m, p ^ m y]` of
  `ℤ[x, y] = MvPolynomial (Fin 2) ℤ`, where `x` and `y` are the two indeterminates `X 0`, `X 1`.

## Main results

* `DCAG.UniversalHomeomorphism.FrobeniusPowerSubring.exists_pow_mem`: `(x + y) ^ p ^ a` and `p ^
  a (x + y)` lie in
  `ℤ[x ^ p ^ n, p ^ n x, y ^ p ^ m, p ^ m y]` for some `a`.
* `satisfiesGeneratingCondition_iff_structuralCondition`: for a field `K` with a subfield `k` and
  a prime `p`, the elements admitting an `n > 0` with `x ^ p ^ n ∈ k` and `p ^ n • x ∈ k` generate
  `K` over `k` if and only if `k = K`, or `char K = p` and `K / k` is purely inseparable.

## References

* [Stacks Project, Tag 0545](https://stacks.math.columbia.edu/tag/0545)
* [Stacks Project, Tag 0BR7](https://stacks.math.columbia.edu/tag/0BR7)
* [Stacks Project, Tag 0BR9](https://stacks.math.columbia.edu/tag/0BR9)
-/

@[expose] public section

namespace DCAG.UniversalHomeomorphism.FrobeniusPowerSubring

open MvPolynomial

/-- The `ℤ`-subalgebra `ℤ[x ^ p ^ n, p ^ n x, y ^ p ^ m, p ^ m y]` of
`ℤ[x, y] = MvPolynomial (Fin 2) ℤ`, where `x = X 0` and `y = X 1`. -/
noncomputable def subringR (p n m : ℕ) : Subalgebra ℤ (MvPolynomial (Fin 2) ℤ) :=
  Algebra.adjoin ℤ {(X 0 : MvPolynomial (Fin 2) ℤ) ^ p ^ n, (p ^ n : ℤ) • X 0, X 1 ^ p ^ m,
    (p ^ m : ℤ) • X 1}

/-- If a `ℤ`-subalgebra contains `z ^ d` and `d • z`, then it contains `d ^ (i % d) • z ^ i`:
writing `i = d * (i / d) + i % d`, that element is `(z ^ d) ^ (i / d) * (d • z) ^ (i % d)`. -/
private theorem zsmul_pow_mem {A : Type*} [CommRing A] {T : Subalgebra ℤ A} {z : A} {d : ℕ}
    (h₁ : z ^ d ∈ T) (h₂ : (d : ℤ) • z ∈ T) (i : ℕ) : (d : ℤ) ^ (i % d) • z ^ i ∈ T := by
  have key : (d : ℤ) ^ (i % d) • z ^ i = (z ^ d) ^ (i / d) * ((d : ℤ) • z) ^ (i % d) := by
    rw [smul_pow, mul_smul_comm, ← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [key]
  exact mul_mem (pow_mem h₁ _) (pow_mem h₂ _)

/-- If a `ℤ`-subalgebra contains `z ^ d`, `d • z`, `w ^ e` and `e • w`, then it contains the
monomial `(c * d ^ (i % d) * e ^ (j % e)) • (z ^ i * w ^ j)` for every integer `c`. -/
private theorem zsmul_mul_pow_mem {A : Type*} [CommRing A] {T : Subalgebra ℤ A} {z w : A}
    {d e : ℕ} (hz : z ^ d ∈ T) (hz' : (d : ℤ) • z ∈ T) (hw : w ^ e ∈ T) (hw' : (e : ℤ) • w ∈ T)
    (c : ℤ) (i j : ℕ) :
    (c * (d : ℤ) ^ (i % d) * (e : ℤ) ^ (j % e)) • (z ^ i * w ^ j) ∈ T := by
  rw [mul_assoc, ← smul_smul, ← smul_mul_smul_comm]
  exact T.smul_mem (mul_mem (zsmul_pow_mem hz hz' i) (zsmul_pow_mem hw hw' j)) c

/-- A `ℤ`-subalgebra containing `d • z` contains `e • z` for every multiple `e` of `d`. -/
private theorem zsmul_mem_of_dvd {A : Type*} [CommRing A] {T : Subalgebra ℤ A} {z : A} {d e : ℤ}
    (hde : d ∣ e) (h : d • z ∈ T) : e • z ∈ T := by
  obtain ⟨c, rfl⟩ := hde
  rw [mul_comm, mul_smul]
  exact T.smul_mem h c

/-- For `0 < k ≤ p ^ a` and `p` prime, `p ^ (a - v_p k)` divides `(p ^ a).choose k`, where `v_p` is
the `p`-adic valuation: the valuation of the binomial coefficient is exactly `a - v_p k`. -/
@[sga "3 VIIA 8.5.1" "vanishing of binomial(p"]
private theorem pow_sub_padicValNat_dvd_choose {p a k : ℕ} (hp : p.Prime) (hk : k ≠ 0)
    (hka : k ≤ p ^ a) : p ^ (a - padicValNat p k) ∣ (p ^ a).choose k := by
  rw [← Nat.factorization_def _ hp, ← Nat.factorization_choose_prime_pow hp hka hk]
  exact Nat.ordProj_dvd _ p

/-- As soon as `n, m ≤ a` and `n * p ^ n + m * p ^ m + n + m ≤ a`, the binomial coefficient
`(p ^ a).choose k` is divisible by the power of `p` that `zsmul_mul_pow_mem` asks of the `k`-th
term of `(x + y) ^ p ^ a`. Indeed the two residues `k % p ^ n` and `(p ^ a - k) % p ^ m` vanish
once `v_p k` is at least `n`, resp. `m`, so the exponent
`n * (k % p ^ n) + m * ((p ^ a - k) % p ^ m)` is bounded by `a - v_p k`. -/
private theorem pow_dvd_choose {p : ℕ} (hp : p.Prime) {n m a : ℕ} (hna : n ≤ a) (hma : m ≤ a)
    (ha : n * p ^ n + m * p ^ m + n + m ≤ a) {k : ℕ} (hk : k ≤ p ^ a) :
    p ^ (n * (k % p ^ n) + m * ((p ^ a - k) % p ^ m)) ∣ (p ^ a).choose k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk₀
  · simp [Nat.mod_eq_zero_of_dvd (pow_dvd_pow p hma)]
  rcases eq_or_lt_of_le hk with rfl | hklt
  · simp [Nat.mod_eq_zero_of_dvd (pow_dvd_pow p hna)]
  set v := padicValNat p k with hv
  have hpv : p ^ v ∣ k := pow_padicValNat_dvd
  have hva : v < a := by
    by_contra hcon
    exact absurd (Nat.le_of_dvd hk₀ ((pow_dvd_pow p (not_lt.mp hcon)).trans hpv)) (by omega)
  have hr : n ≤ v → k % p ^ n = 0 := fun h =>
    Nat.mod_eq_zero_of_dvd ((pow_dvd_pow p h).trans hpv)
  have hr' : m ≤ v → (p ^ a - k) % p ^ m = 0 := fun h =>
    Nat.mod_eq_zero_of_dvd ((pow_dvd_pow p h).trans (Nat.dvd_sub (pow_dvd_pow p hva.le) hpv))
  refine (pow_dvd_pow p ?_).trans (pow_sub_padicValNat_dvd_choose hp hk₀.ne' hk)
  have h₁ : n * (k % p ^ n) ≤ n * p ^ n :=
    Nat.mul_le_mul_left n (Nat.mod_lt _ (pow_pos hp.pos n)).le
  have h₂ : m * ((p ^ a - k) % p ^ m) ≤ m * p ^ m :=
    Nat.mul_le_mul_left m (Nat.mod_lt _ (pow_pos hp.pos m)).le
  rcases Nat.lt_or_ge v n with h | h <;> rcases Nat.lt_or_ge v m with h' | h'
  · omega
  · rw [hr' h']; omega
  · rw [hr h]; omega
  · rw [hr h, hr' h']; omega

/-- Let `p` be a prime number and `n, m > 0`. Then there is an `a` such that both
`(x + y) ^ p ^ a` and `p ^ a (x + y)` lie in `R = ℤ[x ^ p ^ n, p ^ n x, y ^ p ^ m, p ^ m y]`,
where `x = X 0` and `y = X 1`. -/
@[stacks 0545]
theorem exists_pow_mem (p : ℕ) (hp : p.Prime) (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    ∃ a : ℕ, (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) ^ p ^ a ∈ subringR p n m ∧
      (p ^ a : ℤ) • (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) ∈ subringR p n m := by
  have hx : (X 0 : MvPolynomial (Fin 2) ℤ) ^ p ^ n ∈ subringR p n m :=
    Algebra.subset_adjoin (by simp)
  have hx' : ((p ^ n : ℕ) : ℤ) • (X 0 : MvPolynomial (Fin 2) ℤ) ∈ subringR p n m := by
    rw [Nat.cast_pow]
    exact Algebra.subset_adjoin (by simp)
  have hy : (X 1 : MvPolynomial (Fin 2) ℤ) ^ p ^ m ∈ subringR p n m :=
    Algebra.subset_adjoin (by simp)
  have hy' : ((p ^ m : ℕ) : ℤ) • (X 1 : MvPolynomial (Fin 2) ℤ) ∈ subringR p n m := by
    rw [Nat.cast_pow]
    exact Algebra.subset_adjoin (by simp)
  set a := n * p ^ n + m * p ^ m + n + m with ha
  refine ⟨a, ?_, ?_⟩
  · rw [add_pow]
    refine Subalgebra.sum_mem _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    obtain ⟨c, hc⟩ := pow_dvd_choose hp (n := n) (m := m) (by omega) (by omega) ha.ge
      (k := k) (by omega)
    have hcast : ((p ^ a).choose k : ℤ) = (c : ℤ) * ((p ^ n : ℕ) : ℤ) ^ (k % p ^ n) *
        ((p ^ m : ℕ) : ℤ) ^ ((p ^ a - k) % p ^ m) := by
      have hc' := congrArg (Nat.cast (R := ℤ)) hc
      push_cast at hc' ⊢
      rw [hc', pow_add, pow_mul, pow_mul]
      ring
    have hterm : (X 0 : MvPolynomial (Fin 2) ℤ) ^ k * X 1 ^ (p ^ a - k) *
        ((p ^ a).choose k : MvPolynomial (Fin 2) ℤ)
        = ((c : ℤ) * ((p ^ n : ℕ) : ℤ) ^ (k % p ^ n) *
            ((p ^ m : ℕ) : ℤ) ^ ((p ^ a - k) % p ^ m)) •
          ((X 0 : MvPolynomial (Fin 2) ℤ) ^ k * X 1 ^ (p ^ a - k)) := by
      rw [← hcast, zsmul_eq_mul, Int.cast_natCast]
      exact mul_comm _ _
    rw [hterm]
    exact zsmul_mul_pow_mem hx hx' hy hy' _ k (p ^ a - k)
  · rw [smul_add]
    exact add_mem (zsmul_mem_of_dvd (by push_cast; exact pow_dvd_pow _ (by omega)) hx')
      (zsmul_mem_of_dvd (by push_cast; exact pow_dvd_pow _ (by omega)) hy')

end DCAG.UniversalHomeomorphism.FrobeniusPowerSubring

/-- The elements of `K` admitting an `n > 0` with `x ^ p ^ n ∈ k` and `p ^ n • x ∈ k`: the
"arithmetic" generating set of the source, for the extension `K / k` and the prime `p`. -/
private abbrev Subfield.powNsmulSet {K : Type*} [Field K] (k : Subfield K) (p : ℕ) : Set K :=
  {x : K | ∃ n > 0, x ^ p ^ n ∈ k ∧ (p ^ n : ℕ) • x ∈ k}

/-- The image of a subfield under its inclusion into the ambient field is the subfield itself. -/
private theorem Subfield.mem_range_algebraMap_iff {K : Type*} [Field K] {k : Subfield K} {x : K} :
    x ∈ (algebraMap k K).range ↔ x ∈ k :=
  ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

/-- A subfield has the characteristic of the ambient field, hence also its exponential
characteristic. -/
private theorem Subfield.expChar_of_ringChar_eq {K : Type*} [Field K] (k : Subfield K) {p : ℕ}
    [Fact p.Prime] (h : ringChar K = p) : ExpChar k p :=
  have : CharP k p := ((Algebra.ringChar_eq k K).trans h) ▸ ringChar.charP k
  expChar_prime k p

/-- Let `K / k` be a field extension and `p` a prime. Then `K` is generated as a field extension
of `k` by the elements `x` admitting an `n > 0` with `x ^ p ^ n ∈ k` and `p ^ n • x ∈ k` — the
generating condition of the source — if and only if either `k = K`, or the characteristic is `p`
and `K / k` is purely inseparable, which is the source's structural condition.

The two directions are the two halves of the perfect closure: in characteristic `p` the generators
lie in the perfect closure of `k`, which is therefore all of `K`; away from `p` the multiple
`p ^ n • x` of a generator is `x` times a unit of `k`, so the generators lie in `k` already. -/
@[stacks 0BR9]
public theorem satisfiesGeneratingCondition_iff_structuralCondition
    {K : Type*} [Field K] (k : Subfield K) (p : ℕ) (hp : p.Prime) :
    Subfield.closure ((k : Set K) ∪ {x : K | ∃ n > 0, x ^ p ^ n ∈ k ∧ (p ^ n : ℕ) • x ∈ k}) = ⊤ ↔
      k = ⊤ ∨ (ringChar K = p ∧ IsPurelyInseparable k K) := by
  have hpf : Fact p.Prime := ⟨hp⟩
  change Subfield.closure ((k : Set K) ∪ k.powNsmulSet p) = ⊤ ↔ _
  constructor
  · intro hgen
    by_cases hchar : ringChar K = p
    · have hexp : ExpChar k p := k.expChar_of_ringChar_eq hchar
      have hmem : ∀ x : K, x ∈ (perfectClosure k K).toSubfield ↔ ∃ n, x ^ p ^ n ∈ k := fun x => by
        rw [IntermediateField.mem_toSubfield, mem_perfectClosure_iff, ringExpChar.eq k p]
        exact exists_congr fun _ => Subfield.mem_range_algebraMap_iff
      have hle : Subfield.closure ((k : Set K) ∪ k.powNsmulSet p) ≤
          (perfectClosure k K).toSubfield := by
        rw [Subfield.closure_le]
        rintro x (hx | ⟨n, -, hpow, -⟩)
        · exact (hmem x).mpr ⟨0, by simpa using hx⟩
        · exact (hmem x).mpr ⟨n, hpow⟩
      have htop : (perfectClosure k K).toSubfield = ⊤ := top_le_iff.mp (hgen.ge.trans hle)
      refine Or.inr ⟨hchar, (isPurelyInseparable_iff_pow_mem k p).mpr fun x => ?_⟩
      obtain ⟨n, hn⟩ := (hmem x).mp (htop.ge (Subfield.mem_top x))
      exact ⟨n, Subfield.mem_range_algebraMap_iff.mpr hn⟩
    · refine Or.inl ?_
      have hsub : k.powNsmulSet p ⊆ (k : Set K) := by
        rintro x ⟨n, -, -, hsmul⟩
        have hne : ((p ^ n : ℕ) : K) ≠ 0 := by
          rw [Nat.cast_pow]
          exact pow_ne_zero _ (CharP.cast_ne_zero_of_ne_of_prime K hp hchar)
        rw [nsmul_eq_mul] at hsmul
        simpa only [inv_mul_cancel_left₀ hne, SetLike.mem_coe] using
          k.mul_mem (k.inv_mem (natCast_mem k (p ^ n))) hsmul
      rwa [Set.union_eq_self_of_subset_right hsub, Subfield.closure_eq] at hgen
  · rintro (hktop | ⟨hchar, hinsep⟩)
    · rw [eq_top_iff, ← hktop]
      exact fun x hx => Subfield.subset_closure (Or.inl hx)
    · have hexp : ExpChar k p := k.expChar_of_ringChar_eq hchar
      have hck : CharP K p := hchar ▸ ringChar.charP K
      refine eq_top_iff.mpr fun x _ => Subfield.subset_closure (Or.inr ?_)
      obtain ⟨m, hm⟩ := (isPurelyInseparable_iff_pow_mem k p).mp hinsep x
      refine ⟨m + 1, m.succ_pos, ?_, ?_⟩
      · rw [pow_succ, pow_mul]
        exact k.pow_mem (Subfield.mem_range_algebraMap_iff.mp hm) p
      · rw [nsmul_eq_mul, (CharP.cast_eq_zero_iff K p _).mpr (dvd_pow_self p m.succ_ne_zero),
          zero_mul]
        exact k.zero_mem
