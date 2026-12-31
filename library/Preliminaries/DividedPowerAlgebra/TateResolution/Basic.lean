/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Divided powers on a strictly graded-commutative algebra

A graded algebra is strictly graded-commutative if homogeneous elements commute up to the Koszul
sign and those of odd degree have square zero. Its positive even part may carry divided powers;
they are compatible with a differential $d$ if $d(\gamma_n(x)) = d(x) \gamma_{n-1}(x)$.

## Main definitions

* `DividedPowers.TateResolution.evenPart`, `DividedPowers.TateResolution.positiveEvenPart`: the
  even and the positive even part.
* `DividedPowers.TateResolution.gradedPart`: the homogeneous component of an element.
* `DividedPowers.TateResolution.IsStrictlyGradedComm`: strict graded commutativity.
* `DividedPowers.TateResolution.DividedPowerStructure`: divided powers on the positive even part.
* `DividedPowers.TateResolution.IsCompatibleWithDifferential`: their compatibility with a
  differential.

## Implementation notes

As for Mathlib's `DividedPowers`, a divided power is zero outside the positive even part. Degrees
are homological.

## References

* [Stacks Project, Tag 09PG](https://stacks.math.columbia.edu/tag/09PG)
* [Stacks Project, Tag 09PJ](https://stacks.math.columbia.edu/tag/09PJ)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

/-- The even part of a nonnegatively graded algebra. It is an `abbrev` so that the lemmas on
suprema apply. -/
abbrev evenPart (𝒜 : ℕ → Submodule R A) : Submodule R A :=
  ⨆ d : ℕ, 𝒜 (2 * d)

/-- The positive even part of a nonnegatively graded algebra. It is an `abbrev` so that the lemmas
on suprema apply. -/
abbrev positiveEvenPart (𝒜 : ℕ → Submodule R A) : Submodule R A :=
  ⨆ d : ℕ, 𝒜 (2 * (d + 1))

/-- The positive even part is contained in the even part. -/
theorem positiveEvenPart_le_evenPart (𝒜 : ℕ → Submodule R A) :
    positiveEvenPart 𝒜 ≤ evenPart 𝒜 :=
  iSup_le fun d ↦ le_iSup_of_le (d + 1) le_rfl

/-- A homogeneous element of positive even degree lies in the positive even part. -/
theorem mem_positiveEvenPart_of_mem_grade (𝒜 : ℕ → Submodule R A) {d : ℕ} {x : A}
    (hd : 0 < d) (hx : x ∈ 𝒜 (2 * d)) : x ∈ positiveEvenPart 𝒜 := by
  refine Submodule.mem_iSup_of_mem (d - 1) ?_
  simpa [Nat.sub_add_cancel (by lia : 1 ≤ d)] using hx

/-- A homogeneous element of positive even degree lies in the positive even part. -/
theorem mem_positiveEvenPart_of_even (𝒜 : ℕ → Submodule R A) (d : ℕ) (hd : 0 < d)
    (hdeven : Even d) {x : A} (hx : x ∈ 𝒜 d) : x ∈ positiveEvenPart 𝒜 := by
  obtain ⟨k, rfl⟩ := hdeven
  exact mem_positiveEvenPart_of_mem_grade 𝒜 (d := k) (by lia) (by rwa [two_mul])

/-- The sum of the homogeneous pieces of odd degree of a nonnegatively graded algebra. It is an
`abbrev` so that the lemmas on suprema apply. -/
abbrev oddPart (𝒜 : ℕ → Submodule R A) : Submodule R A :=
  ⨆ e : ℕ, 𝒜 (2 * e + 1)

private theorem mul_mem_iSup (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {p q r : ℕ → ℕ}
    (h : ∀ i j, ∃ k, p i + q j = r k) {x y : A} (hx : x ∈ ⨆ i, 𝒜 (p i))
    (hy : y ∈ ⨆ j, 𝒜 (q j)) : x * y ∈ ⨆ k, 𝒜 (r k) := by
  have hle : (⨆ i, 𝒜 (p i)) * (⨆ j, 𝒜 (q j)) ≤ ⨆ k, 𝒜 (r k) := by
    rw [Submodule.iSup_mul]
    refine iSup_le fun i ↦ ?_
    rw [Submodule.mul_iSup]
    refine iSup_le fun j ↦ Submodule.mul_le.mpr fun a ha b hb ↦ ?_
    obtain ⟨k, hk⟩ := h i j
    exact Submodule.mem_iSup_of_mem k (hk ▸ SetLike.mul_mem_graded ha hb)
  exact hle (Submodule.mul_mem_mul hx hy)

/-- The unit lies in the even part. -/
theorem one_mem_evenPart (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] : (1 : A) ∈ evenPart 𝒜 :=
  Submodule.mem_iSup_of_mem 0 (SetLike.one_mem_graded 𝒜)

/-- The even part is stable under multiplication. -/
theorem evenPart_mul_mem (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {x y : A}
    (hx : x ∈ evenPart 𝒜) (hy : y ∈ evenPart 𝒜) : x * y ∈ evenPart 𝒜 :=
  mul_mem_iSup 𝒜 (fun i j ↦ ⟨i + j, by lia⟩) hx hy

/-- The even part is stable under powers. -/
theorem evenPart_pow_mem (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {x : A}
    (hx : x ∈ evenPart 𝒜) (n : ℕ) : x ^ n ∈ evenPart 𝒜 := by
  induction n with
  | zero => simpa using one_mem_evenPart 𝒜
  | succ n ih => exact pow_succ x n ▸ evenPart_mul_mem 𝒜 ih hx

/-- The odd part is stable under multiplication by the even part. -/
theorem evenPart_mul_oddPart_mem (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {x y : A}
    (hx : x ∈ evenPart 𝒜) (hy : y ∈ oddPart 𝒜) : x * y ∈ oddPart 𝒜 :=
  mul_mem_iSup 𝒜 (fun i j ↦ ⟨i + j, by lia⟩) hx hy

/-- The product of two odd elements lies in the positive even part. -/
theorem oddPart_mul_oddPart_mem (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {x y : A}
    (hx : x ∈ oddPart 𝒜) (hy : y ∈ oddPart 𝒜) : x * y ∈ positiveEvenPart 𝒜 :=
  mul_mem_iSup 𝒜 (fun i j ↦ ⟨i + j, by lia⟩) hx hy

/-- The positive even part is stable under multiplication by the even part. -/
theorem evenPart_mul_positiveEvenPart (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    {x y : A} (hx : x ∈ evenPart 𝒜) (hy : y ∈ positiveEvenPart 𝒜) :
    x * y ∈ positiveEvenPart 𝒜 :=
  mul_mem_iSup 𝒜 (fun i j ↦ ⟨i + j, by lia⟩) hx hy

section Map

variable {D : Type*} [Ring D] [Algebra R D] {F : Type*} [FunLike F A D] [RingHomClass F A D]
  (Aᵢ : ℕ → Submodule R A) (Dᵢ : ℕ → Submodule R D)

/-- A degree-preserving homomorphism maps the sum of the pieces of degrees $e(0), e(1), \dots$ to
the sum of the pieces of these degrees. -/
theorem map_mem_iSup_grade (e : ℕ → ℕ) (g : F) (hg : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → g a ∈ Dᵢ m)
    {a : A} (ha : a ∈ ⨆ i, Aᵢ (e i)) : g a ∈ ⨆ i, Dᵢ (e i) := by
  induction ha using Submodule.iSup_induction' with
  | mem i a ha => exact Submodule.mem_iSup_of_mem i (hg _ a ha)
  | zero => simp
  | add a b _ _ ha hb => simpa only [map_add] using Submodule.add_mem _ ha hb

/-- A degree-preserving homomorphism preserves the positive even part. -/
theorem ringHom_mem_positiveEvenPart (g : F) (hg : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → g a ∈ Dᵢ m)
    {a : A} (ha : a ∈ positiveEvenPart Aᵢ) : g a ∈ positiveEvenPart Dᵢ :=
  map_mem_iSup_grade Aᵢ Dᵢ (fun d ↦ 2 * (d + 1)) g hg ha

/-- A degree-preserving homomorphism preserves the odd part. -/
theorem ringHom_mem_oddPart (g : F) (hg : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → g a ∈ Dᵢ m)
    {a : A} (ha : a ∈ oddPart Aᵢ) : g a ∈ oddPart Dᵢ :=
  map_mem_iSup_grade Aᵢ Dᵢ (fun d ↦ 2 * d + 1) g hg ha

end Map

section GradedPart

variable (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- The `m`th homogeneous component of an element of a graded algebra. -/
def gradedPart (x : A) (m : ℕ) : A := ((DirectSum.decompose 𝒜 x m : 𝒜 m) : A)

/-- A homogeneous component is homogeneous of its degree. -/
theorem gradedPart_mem (x : A) (m : ℕ) : gradedPart 𝒜 x m ∈ 𝒜 m :=
  (DirectSum.decompose 𝒜 x m).property

/-- Every homogeneous component of zero is zero. -/
@[simp]
theorem gradedPart_zero (m : ℕ) : gradedPart 𝒜 (0 : A) m = 0 := by
  simp [gradedPart]

/-- Taking a homogeneous component is additive. -/
theorem gradedPart_add (x y : A) (m : ℕ) :
    gradedPart 𝒜 (x + y) m = gradedPart 𝒜 x m + gradedPart 𝒜 y m := by
  simp [gradedPart]

/-- A homogeneous element is its own component in its own degree. -/
theorem gradedPart_of_mem_same {x : A} {m : ℕ} (hx : x ∈ 𝒜 m) :
    gradedPart 𝒜 x m = x := DirectSum.decompose_of_mem_same 𝒜 hx

/-- A homogeneous element has no component in any other degree. -/
theorem gradedPart_of_mem_ne {x : A} {i m : ℕ} (hx : x ∈ 𝒜 i) (h : i ≠ m) :
    gradedPart 𝒜 x m = 0 := DirectSum.decompose_of_mem_ne 𝒜 hx h

/-- The homogeneous component of a finite sum is the sum of the homogeneous components. -/
theorem gradedPart_sum {J : Type*} (s : Finset J) (a : J → A) (m : ℕ) :
    gradedPart 𝒜 (∑ i ∈ s, a i) m = ∑ i ∈ s, gradedPart 𝒜 (a i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, gradedPart_add, ih, Finset.sum_insert hi]

/-- The homogeneous components of a finite sum of homogeneous elements are its terms. -/
theorem gradedPart_sum_homogeneous (s : Finset ℕ) (a : ℕ → A)
    (ha : ∀ i, a i ∈ 𝒜 i) (m : ℕ) (hm : m ∈ s) :
    gradedPart 𝒜 (∑ i ∈ s, a i) m = a m := by
  classical
  rw [gradedPart_sum,
    Finset.sum_eq_single_of_mem m hm fun i _ hne ↦ gradedPart_of_mem_ne 𝒜 (ha i) hne]
  exact gradedPart_of_mem_same 𝒜 (ha m)

/-- The homogeneous components of an element of the positive even part vanish outside the
positive even degrees. -/
theorem gradedPart_eq_zero_of_mem_positiveEvenPart {x : A}
    (hx : x ∈ positiveEvenPart 𝒜) {m : ℕ} (hm : ¬ ∃ k : ℕ, m = 2 * (k + 1)) :
    gradedPart 𝒜 x m = 0 := by
  induction hx using Submodule.iSup_induction' with
  | mem k y hy => exact gradedPart_of_mem_ne 𝒜 hy fun h ↦ hm ⟨k, h.symm⟩
  | zero => simp
  | add y z _ _ ih ih' => rw [gradedPart_add, ih, ih', add_zero]

variable {𝒜} in
/-- An element that is homogeneous of two degrees is zero. -/
theorem eq_zero_of_mem_grade_of_mem_grade {i m : ℕ} {a : A} (him : i ≠ m)
    (hi : a ∈ 𝒜 i) (hm : a ∈ 𝒜 m) : a = 0 :=
  (gradedPart_of_mem_same 𝒜 hm).symm.trans (gradedPart_of_mem_ne 𝒜 hi him)

/-- An element of the positive even part of a graded algebra that lies in degree $0$ is zero. -/
theorem positiveEvenPart_inter_grade_zero_eq_zero
    (x : A) (hx : x ∈ positiveEvenPart 𝒜) (hx0 : x ∈ 𝒜 0) : x = 0 :=
  (gradedPart_of_mem_same 𝒜 hx0).symm.trans
    (gradedPart_eq_zero_of_mem_positiveEvenPart 𝒜 hx (by rintro ⟨k, hk⟩; lia))

/-- A homogeneous element of odd degree in the positive even part is zero. -/
theorem eq_zero_of_mem_odd_grade_of_mem_positiveEvenPart {k : ℕ} {x : A}
    (hx : x ∈ 𝒜 (2 * k + 1)) (hpos : x ∈ positiveEvenPart 𝒜) : x = 0 :=
  (gradedPart_of_mem_same 𝒜 hx).symm.trans
    (gradedPart_eq_zero_of_mem_positiveEvenPart 𝒜 hpos (by rintro ⟨l, hl⟩; lia))

end GradedPart

/-- A graded algebra is strictly graded commutative if homogeneous elements commute with the
Koszul sign and every homogeneous element of odd degree has square zero. -/
@[sga "6 VII 2.1"]
class IsStrictlyGradedComm (𝒜 : ℕ → Submodule R A) : Prop where
  /-- Homogeneous elements commute up to the Koszul sign. -/
  graded_comm : ∀ {i j : ℕ} {x y : A}, x ∈ 𝒜 i → y ∈ 𝒜 j →
    x * y = (-1 : R) ^ (i * j) • (y * x)
  /-- An element of odd degree has square zero. -/
  odd_sq_zero : ∀ {d : ℕ} {x : A}, x ∈ 𝒜 (2 * d + 1) → x ^ 2 = 0

/-- The scalar $(-1)^k$ acts as the element $(-1)^k$. -/
theorem neg_one_pow_smul (k : ℕ) (z : A) : ((-1 : R) ^ k) • z = (-1 : A) ^ k * z := by
  rw [Algebra.smul_def, map_pow, map_neg, map_one]

/-- A homogeneous element of odd degree has square zero. -/
theorem mul_self_eq_zero_of_mem_odd (𝒜 : ℕ → Submodule R A) [IsStrictlyGradedComm 𝒜] (d : ℕ)
    (hd : Odd d) {x : A} (hx : x ∈ 𝒜 d) : x * x = 0 := by
  obtain ⟨e, rfl⟩ := hd
  exact (pow_two x).symm.trans (IsStrictlyGradedComm.odd_sq_zero hx)

/-- Two homogeneous elements of odd degree anticommute. -/
theorem odd_mul_comm {𝒜 : ℕ → Submodule R A} [IsStrictlyGradedComm 𝒜] {k l : ℕ} {x y : A}
    (hx : x ∈ 𝒜 (2 * k + 1)) (hy : y ∈ 𝒜 (2 * l + 1)) : x * y = -(y * x) := by
  have hodd : Odd ((2 * k + 1) * (2 * l + 1)) := (odd_two_mul_add_one k).mul (odd_two_mul_add_one l)
  simpa only [hodd.neg_one_pow, neg_one_smul] using IsStrictlyGradedComm.graded_comm hx hy

/-- For homogeneous $x$ and $y$ of odd degree $(xy)(xz) = 0$. -/
theorem odd_mul_mul_same_left {𝒜 : ℕ → Submodule R A} [IsStrictlyGradedComm 𝒜] {k l : ℕ}
    {x y : A} (hx : x ∈ 𝒜 (2 * k + 1)) (hy : y ∈ 𝒜 (2 * l + 1)) (z : A) :
    x * y * (x * z) = 0 := by
  have hx2 := mul_self_eq_zero_of_mem_odd 𝒜 _ (odd_two_mul_add_one k) hx
  rw [odd_mul_comm hx hy, neg_mul, mul_assoc y, ← mul_assoc x, hx2, zero_mul, mul_zero, neg_zero]

/-- For homogeneous $y$ and $z$ of odd degree $(xy)(zy) = 0$. -/
theorem odd_mul_mul_same_right {𝒜 : ℕ → Submodule R A} [IsStrictlyGradedComm 𝒜] {l m : ℕ}
    {y z : A} (x : A) (hy : y ∈ 𝒜 (2 * l + 1)) (hz : z ∈ 𝒜 (2 * m + 1)) :
    x * y * (z * y) = 0 := by
  have hy2 := mul_self_eq_zero_of_mem_odd 𝒜 _ (odd_two_mul_add_one l) hy
  rw [odd_mul_comm hz hy, mul_neg, mul_assoc x, ← mul_assoc y, hy2, zero_mul, mul_zero, neg_zero]

/-- An element of the even part of a strictly graded-commutative algebra is central. -/
theorem evenPart_mul_comm (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    [IsStrictlyGradedComm 𝒜] {x : A} (hx : x ∈ evenPart 𝒜) (y : A) : x * y = y * x := by
  induction hx using Submodule.iSup_induction' with
  | mem k x hx =>
    induction y using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous j y =>
      simpa [show 2 * k * j = 2 * (k * j) by ring] using
        IsStrictlyGradedComm.graded_comm (𝒜 := 𝒜) hx y.property
    | add y y' hy hy' => rw [mul_add, add_mul, hy, hy']
  | zero => simp
  | add x x' _ _ ihx ihx' => rw [add_mul, mul_add, ihx, ihx']

/-- A divided power structure on the positive even part of a strictly graded-commutative graded
algebra. -/
@[stacks 09PG]
structure DividedPowerStructure (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    [IsStrictlyGradedComm 𝒜] where
  /-- The `n`th divided power, totalized by zero outside the positive even part. -/
  dpow : ℕ → A → A
  /-- The totalized operation vanishes outside its domain. -/
  dpow_null : ∀ {n : ℕ} {x : A}, x ∉ positiveEvenPart 𝒜 → dpow n x = 0
  /-- The zeroth divided power is one on the positive even part. -/
  dpow_zero : ∀ {x : A}, x ∈ positiveEvenPart 𝒜 → dpow 0 x = 1
  /-- The first divided power is the identity. -/
  dpow_one : ∀ {x : A}, x ∈ positiveEvenPart 𝒜 → dpow 1 x = x
  /-- Positive divided powers preserve the positive even part. -/
  dpow_mem : ∀ {n : ℕ} {x : A}, n ≠ 0 → x ∈ positiveEvenPart 𝒜 →
    dpow n x ∈ positiveEvenPart 𝒜
  /-- Divided powers multiply the degree of a positive even homogeneous element. -/
  dpow_mem_grade : ∀ {n d : ℕ} {x : A}, n ≠ 0 → x ∈ positiveEvenPart 𝒜 →
    x ∈ 𝒜 (2 * d) → dpow n x ∈ 𝒜 (2 * n * d)
  /-- Two divided powers of the same element satisfy the binomial coefficient identity. -/
  dpow_mul : ∀ {m n : ℕ} {x : A}, x ∈ positiveEvenPart 𝒜 →
    dpow n x * dpow m x = (Nat.choose (n + m) n : A) * dpow (n + m) x
  /-- An even factor can be extracted from a divided power. -/
  dpow_mul_even : ∀ {n : ℕ} {x y : A}, n ≠ 0 → x ∈ evenPart 𝒜 →
    y ∈ positiveEvenPart 𝒜 → dpow n (x * y) = x ^ n * dpow n y
  /-- Higher divided powers vanish on products of two odd homogeneous elements. -/
  dpow_mul_odd : ∀ {n d e : ℕ} {x y : A}, 1 < n → x ∈ 𝒜 (2 * d + 1) →
    y ∈ 𝒜 (2 * e + 1) → dpow n (x * y) = 0
  /-- Divided powers turn sums into the convolution product. -/
  dpow_add : ∀ {n : ℕ} {x y : A}, x ∈ positiveEvenPart 𝒜 →
    y ∈ positiveEvenPart 𝒜 →
    dpow n (x + y) = ∑ ij ∈ Finset.antidiagonal n, dpow ij.1 x * dpow ij.2 y
  /-- Iterated divided powers satisfy the standard factorial identity. -/
  dpow_dpow : ∀ {m n : ℕ} {x : A}, m ≠ 0 → n ≠ 0 → x ∈ positiveEvenPart 𝒜 →
    dpow n (dpow m x) =
      (((n * m).factorial / (n.factorial * m.factorial ^ n) : ℕ) : A) * dpow (n * m) x

attribute [simp] DividedPowerStructure.dpow_zero DividedPowerStructure.dpow_one

namespace DividedPowerStructure

variable {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]

/-- Two divided power structures are equal if their operations agree. -/
@[ext]
theorem ext {γ δ : DividedPowerStructure 𝒜} (h : γ.dpow = δ.dpow) : γ = δ := by
  cases γ
  cases δ
  cases h
  rfl

/-- The composition of divided powers with Mathlib's coefficient. -/
theorem dpow_dpow_eq_uniformBell_mul (γ : DividedPowerStructure 𝒜) {m n : ℕ}
    (hn : n ≠ 0) {x : A} (hx : x ∈ positiveEvenPart 𝒜) :
    γ.dpow m (γ.dpow n x) = (Nat.uniformBell m n : A) * γ.dpow (m * n) x := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [γ.dpow_zero hx, γ.dpow_zero (γ.dpow_mem hn hx), Nat.uniformBell_zero_left]
  · rw [γ.dpow_dpow hn hm hx, Nat.uniformBell_eq_div m hn, mul_comm m.factorial]

end DividedPowerStructure

/-- The divided powers of zero with a positive index are zero. -/
theorem dpow_zero_eq_zero {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
    (γ : DividedPowerStructure 𝒜) {n : ℕ} (hn : n ≠ 0) : γ.dpow n (0 : A) = 0 := by
  have h := γ.dpow_mul_even hn (x := 0) (y := 0) (Submodule.zero_mem _) (Submodule.zero_mem _)
  rwa [zero_mul, zero_pow hn, zero_mul] at h

/-- The divided powers of a positive even element lie in the even part. -/
theorem dpow_mem_evenPart (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    [IsStrictlyGradedComm 𝒜] (γ : DividedPowerStructure 𝒜) (n : ℕ) {x : A}
    (hx : x ∈ positiveEvenPart 𝒜) : γ.dpow n x ∈ evenPart 𝒜 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [γ.dpow_zero hx]
    exact one_mem_evenPart 𝒜
  · exact positiveEvenPart_le_evenPart 𝒜 (γ.dpow_mem hn.ne' hx)

/-- For $x$ homogeneous of positive even degree $d$ the element $\gamma_n(x)$ has degree $nd$. -/
theorem dpow_mem_grade_of_even (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    [IsStrictlyGradedComm 𝒜] (d : ℕ) (hd : 0 < d) (hdeven : Even d) (γ : DividedPowerStructure 𝒜)
    (x : A) (hx : x ∈ 𝒜 d) (n : ℕ) : γ.dpow n x ∈ 𝒜 (n * d) := by
  have hpos := mem_positiveEvenPart_of_even 𝒜 d hd hdeven hx
  obtain ⟨k, rfl⟩ := hdeven
  rcases eq_or_ne n 0 with rfl | hn
  · rw [γ.dpow_zero hpos, zero_mul]
    exact SetLike.one_mem_graded 𝒜
  · rw [show n * (k + k) = 2 * n * k by ring]
    exact γ.dpow_mem_grade hn hpos (by rwa [two_mul])

open Classical in
/-- The divided powers of a graded algebra whose positive even part is zero: $\gamma_0(0) = 1$, and
all other values are zero. -/
noncomputable def dividedPowerStructureOfPositiveEvenPartEqBot (𝒜 : ℕ → Submodule R A)
    [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜] (h : positiveEvenPart 𝒜 = ⊥) :
    DividedPowerStructure 𝒜 where
  dpow n x := if n = 0 ∧ x = 0 then 1 else 0
  dpow_null {n x} hx := ite_eq_right fun hn : n = 0 ∧ x = 0 ↦ hx (hn.2 ▸ Submodule.zero_mem _)
  dpow_zero hx := ite_eq_left ⟨rfl, h.le hx⟩
  dpow_one hx := by simp [(Submodule.mem_bot R).1 (h.le hx)]
  dpow_mem hn _ := by simp [hn]
  dpow_mem_grade hn _ _ := by simp [hn]
  dpow_mul {m n x} hx := by
    obtain rfl : x = 0 := h.le hx
    rcases n with _ | n <;> rcases m with _ | m <;> simp
  dpow_mul_even hn _ _ := by simp [hn]
  dpow_mul_odd hn _ _ := by simp [Nat.ne_of_gt (zero_lt_one.trans hn)]
  dpow_add {n x y} hx hy := by
    obtain rfl : x = 0 := h.le hx
    obtain rfl : y = 0 := h.le hy
    rcases n with _ | n
    · simp
    · refine (ite_eq_right (by simp)).trans (Finset.sum_eq_zero fun ij hij ↦ ?_).symm
      rcases ij with ⟨_ | i, _ | j⟩ <;> simp_all
  dpow_dpow hm hn _ := by simp [hm, hn]

/-- Divided powers are compatible with a differential $d$ if
$d(\gamma_n(x)) = d(x) \gamma_{n-1}(x)$ for $n > 0$. -/
@[stacks 09PJ]
class IsCompatibleWithDifferential {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜]
    [IsStrictlyGradedComm 𝒜] (γ : DividedPowerStructure 𝒜) (d : A →ₗ[R] A) : Prop where
  /-- The differential of `γₙ(x)` is `d(x) γₙ₋₁(x)`. -/
  d_dpow : ∀ {n : ℕ} {x : A}, n ≠ 0 → x ∈ positiveEvenPart 𝒜 →
    d (γ.dpow n x) = d x * γ.dpow (n - 1) x

end DividedPowers.TateResolution
