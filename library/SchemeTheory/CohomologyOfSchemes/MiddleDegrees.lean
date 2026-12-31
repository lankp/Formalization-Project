/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/MiddleDegrees.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Localization.BaseChange
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import SchemeTheory.CohomologyOfSchemes.TopDegree

/-!
# The Čech complex of a twisting sheaf in monomials

Let `R` be a ring, `n : ℕ` and `d : ℤ`.  The sections of `𝒪(d)` over the open `D₊(∏_{i ∈ S} Tᵢ)` of
the projective space are the families of coefficients of Laurent monomials in `twistChart R n d S`.
The Čech complex of `𝒪(d)` for the standard covering is described by these families.

## Main definitions

* `DCAG.ProjectiveSpace.Cohomology.LaurentCochain`: the families of Laurent polynomials indexed by
  the sets of indices.
* `DCAG.ProjectiveSpace.Cohomology.laurentCechCochains`: the Čech cochains of degree `q` of `𝒪(d)`.
* `DCAG.ProjectiveSpace.Cohomology.laurentCechDiff`,
  `DCAG.ProjectiveSpace.Cohomology.laurentCechDiffRestrict`: the Čech differential.
* `DCAG.ProjectiveSpace.Cohomology.laurentCechHomotopy`: a contracting homotopy outside the
  monomials with negative exponents.
* `DCAG.ProjectiveSpace.Cohomology.laurentCechCohomologyZeroEquiv`: the cocycles of degree zero are
  the sections of the chart with no variable inverted.

## Main results

* `DCAG.ProjectiveSpace.Cohomology.range_laurentCechDiffRestrict`: the complex is exact in the
  degrees `0 < q < n`.
* `DCAG.ProjectiveSpace.Cohomology.laurentCechCochains_eq_bot`: it is zero above the degree `n`.
* `DCAG.ProjectiveSpace.Cohomology.range_laurentTopCechDiff`: the image of its last differential.

## References

* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
-/

@[expose] public noncomputable section

open Finsupp

universe u

namespace DCAG.ProjectiveSpace.Cohomology

variable {R : Type u} [CommRing R] {n : ℕ} {d : ℤ} {q : ℕ}

section FirstNonneg

/-- The index `i` is the least one at which the vector `e` of exponents is nonnegative. -/
def IsFirstNonneg (e : Fin (n + 1) → ℤ) (i : Fin (n + 1)) : Prop :=
  0 ≤ e i ∧ ∀ j < i, e j < 0

/-- It is decidable whether `i` is the least index with nonnegative exponent. -/
instance (e : Fin (n + 1) → ℤ) : DecidablePred (IsFirstNonneg e) := fun i =>
  decidable_of_iff (0 ≤ e i ∧ ∀ j < i, e j < 0) Iff.rfl

/-- A vector of exponents with a nonnegative entry has a least index with nonnegative entry. -/
theorem exists_isFirstNonneg {e : Fin (n + 1) → ℤ} (he : ∃ i, 0 ≤ e i) :
    ∃ i, IsFirstNonneg e i := by
  obtain ⟨i, hi⟩ := he
  obtain ⟨m, hm, hmin⟩ := wellFounded_lt.has_min {k : Fin (n + 1) | 0 ≤ e k} ⟨i, hi⟩
  exact ⟨m, hm, fun j hj => not_le.1 fun h => hmin j h hj⟩

/-- The least index with nonnegative entry is unique. -/
theorem isFirstNonneg_unique {e : Fin (n + 1) → ℤ} {i j : Fin (n + 1)}
    (hi : IsFirstNonneg e i) (hj : IsFirstNonneg e j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hi.1 (not_le.2 (hj.2 i h))
  · exact h
  · exact absurd hj.1 (not_le.2 (hi.2 j h))

/-- If every monomial occurring in `x` has some nonnegative exponent, then `x` is the sum over `i`
of the part of `x` whose least nonnegative exponent is `i`. -/
theorem sum_filter_isFirstNonneg (x : (Fin (n + 1) → ℤ) →₀ R)
    (hx : ∀ e ∈ x.support, ∃ i, 0 ≤ e i) :
    ∑ i : Fin (n + 1), Finsupp.filter (fun e => IsFirstNonneg e i) x = x := by
  refine Finsupp.ext fun e => ?_
  rw [Finsupp.finsetSum_apply]
  by_cases hx0 : x e = 0
  · refine (Finset.sum_eq_zero fun i _ => ?_).trans hx0.symm
    by_cases hi : IsFirstNonneg e i
    · rw [Finsupp.filter_apply_pos (fun e' => IsFirstNonneg e' i) x hi, hx0]
    · rw [Finsupp.filter_apply_neg (fun e' => IsFirstNonneg e' i) x hi]
  · obtain ⟨i, hi⟩ := exists_isFirstNonneg (hx e (Finsupp.mem_support_iff.2 hx0))
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj =>
        Finsupp.filter_apply_neg (fun e' => IsFirstNonneg e' j) x
          fun hcon => hj (isFirstNonneg_unique hcon hi)),
      Finsupp.filter_apply_pos (fun e' => IsFirstNonneg e' i) x hi]

/-- `Finsupp.filter` commutes with finite sums. -/
theorem filter_sum {ι : Type*} (p : (Fin (n + 1) → ℤ) → Prop) [DecidablePred p]
    (s : Finset ι) (f : ι → ((Fin (n + 1) → ℤ) →₀ R)) :
    Finsupp.filter p (∑ i ∈ s, f i) = ∑ i ∈ s, Finsupp.filter p (f i) :=
  map_sum (Finsupp.filterAddHom p) f s

end FirstNonneg

section Signs

/-- Two sign exponents of opposite parity give opposite signs. -/
theorem neg_one_pow_mul_eq_neg {a b c e : ℕ} (h : a + b + 1 = c + e ∨ c + e + 1 = a + b) :
    ((-1 : ℤ) ^ a * (-1) ^ b) = -((-1) ^ c * (-1) ^ e) := by
  rw [← pow_add, ← pow_add]
  rcases h with h | h
  · rw [← h, pow_succ]; ring
  · rw [← h, pow_succ]; ring

/-- The multiplication with a Čech sign, applied twice, is the identity. -/
theorem cechSign_smul_cechSign_smul {M : Type*} [AddCommGroup M] (S : Finset (Fin (n + 1)))
    (i : Fin (n + 1)) (x : M) : Cech.cechSign S i • Cech.cechSign S i • x = x := by
  rw [smul_smul, Cech.cechSign, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_smul]

/-- For `i ∈ S` and `j ∉ S`, removing `i` and then adjoining `j` has the opposite sign of adjoining
`j` and then removing `i`. -/
theorem cechSign_mul_cechSign_erase {S : Finset (Fin (n + 1))} {i j : Fin (n + 1)}
    (hi : i ∈ S) (hj : j ∉ S) :
    Cech.cechSign S i * Cech.cechSign (S.erase i) j
      = -(Cech.cechSign S j * Cech.cechSign (insert j S) i) := by
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  rw [Cech.cechSign, Cech.cechSign, Cech.cechSign, Cech.cechSign, Finset.filter_erase,
    Finset.filter_insert]
  refine neg_one_pow_mul_eq_neg ?_
  rcases lt_or_gt_of_ne hij with h | h
  · have hmem : i ∈ Finset.filter (fun x => x < j) S := Finset.mem_filter.2 ⟨hi, h⟩
    have hpos : 0 < (Finset.filter (fun x => x < j) S).card := Finset.card_pos.2 ⟨i, hmem⟩
    rw [Finset.card_erase_of_mem hmem, ite_eq_right (show ¬ j < i from not_lt.2 h.le)]
    lia
  · have hnot : i ∉ Finset.filter (fun x => x < j) S := fun hcon =>
      absurd (Finset.mem_filter.1 hcon).2 (not_lt.2 h.le)
    have hnot2 : j ∉ Finset.filter (fun x => x < i) S := fun hcon =>
      hj (Finset.mem_filter.1 hcon).1
    rw [Finset.erase_eq_of_notMem hnot, ite_eq_left h, Finset.card_insert_of_notMem hnot2]
    lia

/-- The two orders of removing `i` and `j` from `S` have opposite signs. -/
theorem cechSign_mul_cechSign_erase_swap {S : Finset (Fin (n + 1))} {i j : Fin (n + 1)}
    (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    Cech.cechSign S i * Cech.cechSign (S.erase i) j
      = -(Cech.cechSign S j * Cech.cechSign (S.erase j) i) := by
  rw [Cech.cechSign, Cech.cechSign, Cech.cechSign, Cech.cechSign, Finset.filter_erase,
    Finset.filter_erase]
  refine neg_one_pow_mul_eq_neg ?_
  rcases lt_or_gt_of_ne hij with h | h
  · have hmem : i ∈ Finset.filter (fun x => x < j) S := Finset.mem_filter.2 ⟨hi, h⟩
    have hpos : 0 < (Finset.filter (fun x => x < j) S).card := Finset.card_pos.2 ⟨i, hmem⟩
    have hnot : j ∉ Finset.filter (fun x => x < i) S := fun hcon =>
      absurd (Finset.mem_filter.1 hcon).2 (not_lt.2 h.le)
    rw [Finset.card_erase_of_mem hmem, Finset.erase_eq_of_notMem hnot]
    lia
  · have hmem : j ∈ Finset.filter (fun x => x < i) S := Finset.mem_filter.2 ⟨hj, h⟩
    have hpos : 0 < (Finset.filter (fun x => x < i) S).card := Finset.card_pos.2 ⟨j, hmem⟩
    have hnot : i ∉ Finset.filter (fun x => x < j) S := fun hcon =>
      absurd (Finset.mem_filter.1 hcon).2 (not_lt.2 h.le)
    rw [Finset.card_erase_of_mem hmem, Finset.erase_eq_of_notMem hnot]
    lia

/-- The double sum of an antisymmetric family over the ordered pairs of distinct elements of a
finite set is zero. -/
theorem sum_sum_erase_eq_zero {α : Type*} [DecidableEq α] {M : Type*} [AddCommGroup M]
    (S : Finset α) (g : α → α → M)
    (hg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → g i j = -g j i) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, g i j = 0 := by
  have hconv : ∑ i ∈ S, ∑ j ∈ S.erase i, g i j = ∑ p ∈ S.offDiag, g p.1 p.2 := by
    rw [Finset.sum_sigma']
    apply Finset.sum_nbij' (fun p => (p.1, p.2)) (fun p => ⟨p.1, p.2⟩)
    · rintro ⟨a, b⟩ hab
      simp only [Finset.mem_sigma, Finset.mem_erase] at hab
      simp [Finset.mem_offDiag, hab.1, hab.2.2, Ne.symm hab.2.1]
    · rintro ⟨a, b⟩ hab
      simp only [Finset.mem_offDiag] at hab
      simp [Finset.mem_sigma, Finset.mem_erase, hab.1, hab.2.1, Ne.symm hab.2.2]
    · rintro ⟨a, b⟩ _; rfl
    · rintro ⟨a, b⟩ _; rfl
    · rintro ⟨a, b⟩ _; rfl
  rw [hconv]
  apply Finset.sum_involution (fun p _ => (p.2, p.1))
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_offDiag] at hab
    rw [hg a hab.1 b hab.2.1 hab.2.2]; simp
  · rintro ⟨a, b⟩ hab hfne
    simp only [Finset.mem_offDiag] at hab
    simp only [ne_eq, Prod.mk.injEq, not_and]
    intro hba; exact absurd hba.symm hab.2.2
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_offDiag] at hab ⊢
    exact ⟨hab.2.1, hab.1, Ne.symm hab.2.2⟩
  · rintro ⟨a, b⟩ _; rfl

end Signs

section Complex

/-- The families of Laurent polynomials, given by their coefficients, indexed by the sets of indices
of the standard covering; reducible, for the module structure. -/
abbrev LaurentCochain (R : Type u) [CommRing R] (n : ℕ) : Type u :=
  Finset (Fin (n + 1)) → ((Fin (n + 1) → ℤ) →₀ R)

/-- The Čech differential `(d c)_S = ∑_{i ∈ S} ± c_{S ∖ {i}}`, the sign given by the position of `i`
in `S`. -/
def laurentCechDiff (R : Type u) [CommRing R] (n : ℕ) :
    LaurentCochain R n →ₗ[R] LaurentCochain R n where
  toFun c S := ∑ i ∈ S, Cech.cechSign S i • c (S.erase i)
  map_add' c₁ c₂ := funext fun S => by
    simp only [Pi.add_apply, smul_add]
    exact Finset.sum_add_distrib
  map_smul' r c := funext fun S => by
    simp only [Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ r _

/-- The value of the Čech differential at `S` is `∑_{i ∈ S} ± c_{S ∖ {i}}`. -/
@[simp]
theorem laurentCechDiff_apply (c : LaurentCochain R n) (S : Finset (Fin (n + 1))) :
    laurentCechDiff R n c S = ∑ i ∈ S, Cech.cechSign S i • c (S.erase i) := rfl

/-- The Čech differential squares to zero. -/
theorem laurentCechDiff_comp_self :
    (laurentCechDiff R n).comp (laurentCechDiff R n) = 0 := by
  refine LinearMap.ext fun c => funext fun S => ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, laurentCechDiff_apply,
    Finset.sum_congr rfl fun i (hi : i ∈ S) => by
      rw [laurentCechDiff_apply, Finset.smul_sum,
        Finset.sum_congr rfl fun j (hj : j ∈ S.erase i) => smul_smul _ _ _]]
  refine sum_sum_erase_eq_zero S _ fun i hi j hj hij => ?_
  rw [cechSign_mul_cechSign_erase_swap hi hj hij, neg_smul, Finset.erase_right_comm]

/-- The homotopy `h`: the value of `h c` at `T` is the sum over `i ∉ T`, with the Čech sign, of the
part of `c` at `T ∪ {i}` on the monomials with first nonnegative exponent at `i`. -/
def laurentCechHomotopy (R : Type u) [CommRing R] (n : ℕ) :
    LaurentCochain R n →ₗ[R] LaurentCochain R n where
  toFun c T := ∑ i ∈ Tᶜ, Cech.cechSign T i •
    Finsupp.filter (fun e => IsFirstNonneg e i) (c (insert i T))
  map_add' c₁ c₂ := funext fun T => by
    simp only [Pi.add_apply, Finsupp.filter_add, smul_add]
    exact Finset.sum_add_distrib
  map_smul' r c := funext fun T => by
    simp only [Pi.smul_apply, Finsupp.filter_smul, Finset.smul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ r _

/-- The value of `h c` at `T` is the sum over `i ∉ T`, with the Čech sign, of the part of `c` at `T
∪ {i}` on the monomials with first nonnegative exponent at `i`. -/
@[simp]
theorem laurentCechHomotopy_apply (c : LaurentCochain R n) (T : Finset (Fin (n + 1))) :
    laurentCechHomotopy R n c T = ∑ i ∈ Tᶜ, Cech.cechSign T i •
      Finsupp.filter (fun e => IsFirstNonneg e i) (c (insert i T)) := rfl

/-- The value of `d (h c)` at `S` as a double sum. -/
theorem laurentCechDiff_laurentCechHomotopy_apply (c : LaurentCochain R n)
    (S : Finset (Fin (n + 1))) :
    laurentCechDiff R n (laurentCechHomotopy R n c) S
      = (∑ i ∈ S, Finsupp.filter (fun e => IsFirstNonneg e i) (c S))
        + ∑ i ∈ S, ∑ j ∈ Sᶜ, (Cech.cechSign S i * Cech.cechSign (S.erase i) j) •
            Finsupp.filter (fun e => IsFirstNonneg e j) (c (insert j (S.erase i))) := by
  have key : ∀ i ∈ S, Cech.cechSign S i • laurentCechHomotopy R n c (S.erase i)
      = Finsupp.filter (fun e => IsFirstNonneg e i) (c S)
        + ∑ j ∈ Sᶜ, (Cech.cechSign S i * Cech.cechSign (S.erase i) j) •
            Finsupp.filter (fun e => IsFirstNonneg e j) (c (insert j (S.erase i))) := by
    intro i hi
    have hiC : i ∉ Sᶜ := fun hcon => (Finset.mem_compl.1 hcon) hi
    rw [laurentCechHomotopy_apply, Finset.compl_erase, Finset.smul_sum,
      Finset.sum_insert hiC, Cech.cechSign_erase, cechSign_smul_cechSign_smul,
      Finset.insert_erase hi]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => smul_smul _ _ _)
  rw [laurentCechDiff_apply, Finset.sum_congr rfl key, Finset.sum_add_distrib]

/-- The value of `h (d c)` at `S` as a double sum. -/
theorem laurentCechHomotopy_laurentCechDiff_apply (c : LaurentCochain R n)
    (S : Finset (Fin (n + 1))) :
    laurentCechHomotopy R n (laurentCechDiff R n c) S
      = (∑ j ∈ Sᶜ, Finsupp.filter (fun e => IsFirstNonneg e j) (c S))
        + ∑ j ∈ Sᶜ, ∑ i ∈ S, (Cech.cechSign S j * Cech.cechSign (insert j S) i) •
            Finsupp.filter (fun e => IsFirstNonneg e j) (c (insert j (S.erase i))) := by
  have key : ∀ j ∈ Sᶜ, Cech.cechSign S j •
        Finsupp.filter (fun e => IsFirstNonneg e j) (laurentCechDiff R n c (insert j S))
      = Finsupp.filter (fun e => IsFirstNonneg e j) (c S)
        + ∑ i ∈ S, (Cech.cechSign S j * Cech.cechSign (insert j S) i) •
            Finsupp.filter (fun e => IsFirstNonneg e j) (c (insert j (S.erase i))) := by
    intro j hj
    have hjS : j ∉ S := Finset.mem_compl.1 hj
    rw [laurentCechDiff_apply, filter_sum, Finset.smul_sum, Finset.sum_insert hjS]
    refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun i hi => ?_)
    · rw [Finsupp.filter_smul, Cech.cechSign_insert, cechSign_smul_cechSign_smul,
        Finset.erase_insert hjS]
    · have hne : j ≠ i := by rintro rfl; exact hjS hi
      rw [Finsupp.filter_smul, smul_smul, Finset.erase_insert_of_ne hne]
  rw [laurentCechHomotopy_apply, Finset.sum_congr rfl key, Finset.sum_add_distrib]

/-- If every monomial in `c` has a nonnegative exponent, then `d (h c) + h (d c) = c`. -/
theorem laurentCechDiff_laurentCechHomotopy_add (c : LaurentCochain R n)
    (hc : ∀ (S : Finset (Fin (n + 1))) (e : Fin (n + 1) → ℤ), e ∈ (c S).support → ∃ i, 0 ≤ e i) :
    laurentCechDiff R n (laurentCechHomotopy R n c)
      + laurentCechHomotopy R n (laurentCechDiff R n c) = c := by
  refine funext fun S => ?_
  have hcross : (∑ i ∈ S, ∑ j ∈ Sᶜ, (Cech.cechSign S i * Cech.cechSign (S.erase i) j) •
        Finsupp.filter (fun e => IsFirstNonneg e j) (c (insert j (S.erase i))))
      + ∑ j ∈ Sᶜ, ∑ i ∈ S, (Cech.cechSign S j * Cech.cechSign (insert j S) i) •
          Finsupp.filter (fun e => IsFirstNonneg e j) (c (insert j (S.erase i))) = 0 := by
    rw [Finset.sum_comm (s := Sᶜ) (t := S), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [← add_smul, cechSign_mul_cechSign_erase hi (Finset.mem_compl.1 hj), neg_add_cancel,
      zero_smul]
  rw [Pi.add_apply, laurentCechDiff_laurentCechHomotopy_apply,
    laurentCechHomotopy_laurentCechDiff_apply, add_add_add_comm, hcross, add_zero,
    Finset.sum_add_sum_compl]
  exact sum_filter_isFirstNonneg (c S) (hc S)

end Complex

section Cochains

/-- The Čech cochains of degree `q` of `𝒪(d)`: the families with value in `twistChart R n d S` at
the sets `S` with `q + 1` elements and zero at the other sets. -/
def laurentCechCochains (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (q : ℕ) :
    Submodule R (LaurentCochain R n) where
  carrier := {c | (∀ S : Finset (Fin (n + 1)), c S ∈ twistChart R n d (S : Set (Fin (n + 1)))) ∧
    ∀ S : Finset (Fin (n + 1)), S.card ≠ q + 1 → c S = 0}
  add_mem' h₁ h₂ := ⟨fun S => add_mem (h₁.1 S) (h₂.1 S), fun S hS => by
    rw [Pi.add_apply, h₁.2 S hS, h₂.2 S hS, add_zero]⟩
  zero_mem' := ⟨fun S => zero_mem _, fun _ _ => rfl⟩
  smul_mem' r c h := ⟨fun S => Submodule.smul_mem _ r (h.1 S), fun S hS => by
    rw [Pi.smul_apply, h.2 S hS, smul_zero]⟩

/-- The condition for a family to be a Čech cochain of degree `q`. -/
@[simp]
theorem mem_laurentCechCochains {c : LaurentCochain R n} :
    c ∈ laurentCechCochains R n d q ↔
      (∀ S : Finset (Fin (n + 1)), c S ∈ twistChart R n d (S : Set (Fin (n + 1)))) ∧
        ∀ S : Finset (Fin (n + 1)), S.card ≠ q + 1 → c S = 0 :=
  Iff.rfl

/-- The family with value `x` at a set `S` with `q + 1` elements and zero at the other sets is a
Čech cochain of degree `q`, if `x` lies in `twistChart R n d S`. -/
theorem single_mem_laurentCechCochains {S : Finset (Fin (n + 1))} (hS : S.card = q + 1)
    {x : (Fin (n + 1) → ℤ) →₀ R} (hx : x ∈ twistChart R n d (S : Set (Fin (n + 1)))) :
    (Pi.single S x : LaurentCochain R n) ∈ laurentCechCochains R n d q := by
  refine ⟨fun T => ?_, fun T hT => ?_⟩
  · rcases eq_or_ne T S with rfl | h
    · rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]
      exact zero_mem _
  · rw [Pi.single_eq_of_ne]
    rintro rfl
    exact hT hS

/-- The Čech differential takes degree-`q` cochains to degree-`(q + 1)` cochains. -/
theorem laurentCechDiff_mem_laurentCechCochains {c : LaurentCochain R n}
    (hc : c ∈ laurentCechCochains R n d q) :
    laurentCechDiff R n c ∈ laurentCechCochains R n d (q + 1) := by
  refine ⟨fun S => Submodule.sum_mem _ fun i hi => zsmul_mem ?_ _, fun S hS => ?_⟩
  · exact twistChart_mono (fun x hx => Finset.mem_coe.2 (Finset.erase_subset i S
      (Finset.mem_coe.1 hx))) ((mem_laurentCechCochains.1 hc).1 (S.erase i))
  · refine Finset.sum_eq_zero fun i hi => ?_
    rw [(mem_laurentCechCochains.1 hc).2 (S.erase i) (fun hcon => hS ?_), smul_zero]
    rw [← Finset.card_erase_add_one hi, hcon]

/-- The homotopy maps the cochains of degree `q + 1` to cochains of degree `q`. -/
theorem laurentCechHomotopy_mem_laurentCechCochains {c : LaurentCochain R n}
    (hc : c ∈ laurentCechCochains R n d (q + 1)) :
    laurentCechHomotopy R n c ∈ laurentCechCochains R n d q := by
  refine ⟨fun T => Submodule.sum_mem _ fun i hi => zsmul_mem ?_ _, fun T hT => ?_⟩
  · intro e he
    have hsupp : e ∈ (c (insert i T)).support.filter (fun e => IsFirstNonneg e i) := by
      have h := Finset.mem_coe.1 he
      rwa [Finsupp.support_filter] at h
    obtain ⟨he', hfirst⟩ := Finset.mem_filter.1 hsupp
    have hmem := (mem_laurentCechCochains.1 hc).1 (insert i T) (Finset.mem_coe.2 he')
    refine ⟨hmem.1, fun k hk => ?_⟩
    by_cases hki : k = i
    · exact hki ▸ hfirst.1
    · exact hmem.2 k fun hcon => (Finset.mem_insert.1 (Finset.mem_coe.1 hcon)).elim hki
        (fun h => hk (Finset.mem_coe.2 h))
  · refine Finset.sum_eq_zero fun i hi => ?_
    have hcard := Finset.card_insert_of_notMem (Finset.mem_compl.1 hi)
    have hz : c (insert i T) = 0 :=
      (mem_laurentCechCochains.1 hc).2 (insert i T) (by lia)
    rw [hz, Finsupp.filter_zero, smul_zero]

/-- For `q < n`, every monomial in a Čech cochain of degree `q` has a nonnegative exponent. -/
theorem exists_nonneg_of_mem_laurentCechCochains (hq : q + 1 ≤ n) {c : LaurentCochain R n}
    (hc : c ∈ laurentCechCochains R n d q) (S : Finset (Fin (n + 1)))
    (e : Fin (n + 1) → ℤ) (he : e ∈ (c S).support) : ∃ i, 0 ≤ e i := by
  by_cases hS : S.card = q + 1
  · have hne : Sᶜ.Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_compl, Fintype.card_fin, hS]; lia)
    obtain ⟨k, hk⟩ := hne
    exact ⟨k, ((mem_laurentCechCochains.1 hc).1 S (Finset.mem_coe.2 he)).2 k
      fun hcon => Finset.mem_compl.1 hk (Finset.mem_coe.1 hcon)⟩
  · rw [(mem_laurentCechCochains.1 hc).2 S hS] at he
    exact absurd he (by simp)

/-- There are no nonzero Čech cochains of degree `q > n`. -/
theorem laurentCechCochains_eq_bot (hq : n < q) : laurentCechCochains R n d q = ⊥ := by
  refine le_antisymm (fun c hc => (Submodule.mem_bot R).2 (funext fun S => ?_)) bot_le
  refine (mem_laurentCechCochains.1 hc).2 S fun hcon => ?_
  have h := S.card_le_univ
  rw [hcon, Fintype.card_fin] at h
  lia

end Cochains

section Vanishing

/-- A Čech cocycle in which every monomial has a nonnegative exponent is a coboundary. -/
theorem exists_laurentCechDiff_eq_of_exists_nonneg {c : LaurentCochain R n}
    (hc : c ∈ laurentCechCochains R n d (q + 1))
    (hnn : ∀ (S : Finset (Fin (n + 1))) (e : Fin (n + 1) → ℤ), e ∈ (c S).support → ∃ i, 0 ≤ e i)
    (hdc : laurentCechDiff R n c = 0) :
    ∃ b ∈ laurentCechCochains R n d q, laurentCechDiff R n b = c := by
  refine ⟨laurentCechHomotopy R n c, laurentCechHomotopy_mem_laurentCechCochains hc, ?_⟩
  have h := laurentCechDiff_laurentCechHomotopy_add c hnn
  rwa [hdc, map_zero, add_zero] at h

/-- For `q + 1 < n`, a Čech cocycle of degree `q + 1` is a coboundary. -/
theorem exists_laurentCechDiff_eq (hq : q + 2 ≤ n) {c : LaurentCochain R n}
    (hc : c ∈ laurentCechCochains R n d (q + 1)) (hdc : laurentCechDiff R n c = 0) :
    ∃ b ∈ laurentCechCochains R n d q, laurentCechDiff R n b = c :=
  exists_laurentCechDiff_eq_of_exists_nonneg hc
    (exists_nonneg_of_mem_laurentCechCochains (by lia) hc) hdc

/-- The Čech differential from the cochains of degree `q` to those of degree `q + 1`. -/
def laurentCechDiffRestrict (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (q : ℕ) :
    laurentCechCochains R n d q →ₗ[R] laurentCechCochains R n d (q + 1) :=
  (laurentCechDiff R n).restrict fun _ hc => laurentCechDiff_mem_laurentCechCochains hc

/-- The differential of cochains is the restriction of `laurentCechDiff`. -/
@[simp]
theorem laurentCechDiffRestrict_coe (c : laurentCechCochains R n d q) :
    (laurentCechDiffRestrict R n d q c : LaurentCochain R n) = laurentCechDiff R n c :=
  rfl

/-- Čech coboundaries are Čech cocycles. -/
theorem range_laurentCechDiffRestrict_le_ker :
    LinearMap.range (laurentCechDiffRestrict R n d q)
      ≤ LinearMap.ker (laurentCechDiffRestrict R n d (q + 1)) := by
  rintro _ ⟨b, rfl⟩
  refine LinearMap.mem_ker.2 (Subtype.ext ?_)
  change laurentCechDiff R n (laurentCechDiff R n (b : LaurentCochain R n)) = 0
  exact LinearMap.congr_fun laurentCechDiff_comp_self (b : LaurentCochain R n)

/-- If every cocycle of degree `q + 1` is the differential of a cochain of degree `q`, then the
image of the differential is the kernel of the next one. -/
private theorem range_laurentCechDiffRestrict_eq_ker
    (h : ∀ c ∈ laurentCechCochains R n d (q + 1), laurentCechDiff R n c = 0 →
      ∃ b ∈ laurentCechCochains R n d q, laurentCechDiff R n b = c) :
    LinearMap.range (laurentCechDiffRestrict R n d q)
      = LinearMap.ker (laurentCechDiffRestrict R n d (q + 1)) :=
  le_antisymm range_laurentCechDiffRestrict_le_ker fun c hc => by
    obtain ⟨b, hb, hbc⟩ := h c c.2 (congrArg Subtype.val (LinearMap.mem_ker.1 hc))
    exact ⟨⟨b, hb⟩, Subtype.ext hbc⟩

/-- For `q + 1 < n`, the Čech complex of `𝒪(d)` is exact in degree `q + 1`. -/
theorem range_laurentCechDiffRestrict (hq : q + 2 ≤ n) :
    LinearMap.range (laurentCechDiffRestrict R n d q)
      = LinearMap.ker (laurentCechDiffRestrict R n d (q + 1)) :=
  range_laurentCechDiffRestrict_eq_ker fun _ hc => exists_laurentCechDiff_eq hq hc

/-- The Čech sign of the smaller element of a two-element index set is `+1`. -/
theorem cechSign_pair_left {a b : Fin (n + 1)} (hab : a < b) :
    Cech.cechSign ({a, b} : Finset (Fin (n + 1))) a = 1 := by
  simp [Cech.cechSign, Finset.filter_insert, Finset.filter_singleton, not_lt.2 hab.le]

/-- The Čech sign of the larger element of a two-element index set is `-1`. -/
theorem cechSign_pair_right {a b : Fin (n + 1)} (hab : a < b) :
    Cech.cechSign ({a, b} : Finset (Fin (n + 1))) b = -1 := by
  simp [Cech.cechSign, Finset.filter_insert, Finset.filter_singleton, hab]

/-- The Čech differential on an overlap of two standard opens is the difference of the two
restrictions. -/
theorem laurentCechDiff_apply_pair (c : LaurentCochain R n) {a b : Fin (n + 1)} (hab : a < b) :
    laurentCechDiff R n c {a, b} = c {b} - c {a} := by
  have hne : a ≠ b := ne_of_lt hab
  have h1 : ({a, b} : Finset (Fin (n + 1))).erase a = {b} :=
    Finset.erase_insert (by simp [hne])
  have h2 : ({a, b} : Finset (Fin (n + 1))).erase b = {a} := by
    rw [Finset.erase_insert_of_ne hne]; simp
  rw [laurentCechDiff_apply, Finset.sum_pair hne, cechSign_pair_left hab,
    cechSign_pair_right hab, h1, h2, one_smul, neg_one_smul, sub_eq_add_neg]

/-- A Čech cocycle of degree zero has the same value on all standard opens. -/
theorem apply_singleton_eq_of_laurentCechDiff_eq_zero {c : LaurentCochain R n}
    (hc : laurentCechDiff R n c = 0) (i j : Fin (n + 1)) : c {i} = c {j} := by
  have key : ∀ a b : Fin (n + 1), a < b → c {a} = c {b} := by
    intro a b hab
    have h := congrFun hc ({a, b} : Finset (Fin (n + 1)))
    rw [laurentCechDiff_apply_pair c hab, Pi.zero_apply, sub_eq_zero] at h
    exact h.symm
  rcases lt_trichotomy i j with h | h | h
  · exact key i j h
  · rw [h]
  · exact (key j i h).symm

/-- The cochain of degree zero with value a given section on every standard open. -/
def laurentDiagonalCochain (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) :
    twistChart R n d (∅ : Set (Fin (n + 1))) →ₗ[R] LaurentCochain R n where
  toFun z S := if S.card = 1 then (z : (Fin (n + 1) → ℤ) →₀ R) else 0
  map_add' z w := funext fun S => by by_cases hS : S.card = 1 <;> simp [hS]
  map_smul' r z := funext fun S => by by_cases hS : S.card = 1 <;> simp [hS]

/-- The value of `laurentDiagonalCochain` is the given section at a set with one element and zero
otherwise. -/
@[simp]
theorem laurentDiagonalCochain_apply (z : twistChart R n d (∅ : Set (Fin (n + 1))))
    (S : Finset (Fin (n + 1))) :
    laurentDiagonalCochain R n d z S =
      if S.card = 1 then (z : (Fin (n + 1) → ℤ) →₀ R) else 0 :=
  rfl

/-- For a section of degree `d` of the chart with no variable inverted, `laurentDiagonalCochain` is
a Čech cochain of degree zero. -/
theorem laurentDiagonalCochain_mem (z : twistChart R n d (∅ : Set (Fin (n + 1)))) :
    laurentDiagonalCochain R n d z ∈ laurentCechCochains R n d 0 := by
  refine ⟨fun S => ?_, fun S hS => ?_⟩
  · rw [laurentDiagonalCochain_apply]
    by_cases hc : S.card = 1
    · rw [ite_eq_left hc]
      exact twistChart_mono (Set.empty_subset _) z.2
    · rw [ite_eq_right hc]
      exact zero_mem _
  · rw [laurentDiagonalCochain_apply, ite_eq_right (by simpa using hS)]

/-- The cochain `laurentDiagonalCochain` is a cocycle. -/
theorem laurentCechDiff_laurentDiagonalCochain (z : twistChart R n d (∅ : Set (Fin (n + 1)))) :
    laurentCechDiff R n (laurentDiagonalCochain R n d z) = 0 := by
  have key : ∀ u v : Fin (n + 1), u < v →
      laurentCechDiff R n (laurentDiagonalCochain R n d z) {u, v} = 0 := fun u v huv => by
    rw [laurentCechDiff_apply_pair _ huv]
    simp
  refine funext fun S => ?_
  by_cases hS : S.card = 2
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hS
    rcases lt_or_gt_of_ne hab with h | h
    · exact key a b h
    · rw [Finset.pair_comm]
      exact key b a h
  · rw [laurentCechDiff_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hcard := Finset.card_erase_of_mem hi
    have hpos := Finset.card_pos.2 ⟨i, hi⟩
    rw [laurentDiagonalCochain_apply, ite_eq_right (by lia), smul_zero]

/-- The map `laurentDiagonalCochain` is injective. -/
theorem laurentDiagonalCochain_injective :
    Function.Injective (laurentDiagonalCochain R n d) := fun z w h =>
  Subtype.ext (by simpa using congrFun h ({0} : Finset (Fin (n + 1))))

/-- The homomorphism from the sections of degree `d` of the chart with no variable inverted to the
cocycles of degree zero. -/
def laurentDiagonalCocycle (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) :
    twistChart R n d (∅ : Set (Fin (n + 1))) →ₗ[R]
      LinearMap.ker (laurentCechDiffRestrict R n d 0) :=
  LinearMap.codRestrict _
    (LinearMap.codRestrict (laurentCechCochains R n d 0) (laurentDiagonalCochain R n d)
      laurentDiagonalCochain_mem)
    fun z => LinearMap.mem_ker.2 (Subtype.ext (laurentCechDiff_laurentDiagonalCochain z))

/-- The underlying cochain of `laurentDiagonalCocycle` is `laurentDiagonalCochain`. -/
@[simp]
theorem laurentDiagonalCocycle_coe (z : twistChart R n d (∅ : Set (Fin (n + 1)))) :
    ((laurentDiagonalCocycle R n d z : laurentCechCochains R n d 0) : LaurentCochain R n)
      = laurentDiagonalCochain R n d z :=
  rfl

/-- For `n > 0`, the isomorphism of the sections of degree `d` of the chart with no variable
inverted with the Čech cocycles of degree zero. -/
def laurentCechCohomologyZeroEquiv (hn : 0 < n) :
    twistChart R n d (∅ : Set (Fin (n + 1))) ≃ₗ[R]
      LinearMap.ker (laurentCechDiffRestrict R n d 0) :=
  LinearEquiv.ofBijective (laurentDiagonalCocycle R n d)
    ⟨fun z w h => laurentDiagonalCochain_injective
        (congrArg (fun x : LinearMap.ker (laurentCechDiffRestrict R n d 0) =>
          ((x : laurentCechCochains R n d 0) : LaurentCochain R n)) h),
      fun c => by
        have hz : laurentCechDiff R n (c : LaurentCochain R n) = 0 :=
          congrArg Subtype.val (LinearMap.mem_ker.1 c.2)
        have hmem : (c : LaurentCochain R n) {(0 : Fin (n + 1))}
            ∈ twistChart R n d (∅ : Set (Fin (n + 1))) := by
          rw [← twistChart_iInf_singleton n hn d]
          refine (Submodule.mem_iInf _).2 fun i => ?_
          rw [apply_singleton_eq_of_laurentCechDiff_eq_zero hz 0 i, ← Finset.coe_singleton]
          exact (mem_laurentCechCochains.1 (c : laurentCechCochains R n d 0).2).1 {i}
        refine ⟨⟨_, hmem⟩, Subtype.ext (Subtype.ext (funext fun S => ?_))⟩
        rw [laurentDiagonalCocycle_coe, laurentDiagonalCochain_apply]
        by_cases hS : S.card = 1
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hS
          rw [ite_eq_left (by simp)]
          exact apply_singleton_eq_of_laurentCechDiff_eq_zero hz 0 i
        · rw [ite_eq_right hS,
            (mem_laurentCechCochains.1 (c : laurentCechCochains R n d 0).2).2 S
              (by simpa using hS)]⟩

/-- The last Čech differential, with values in the sections over `D₊(T₀ ⋯ Tₙ)`, for `n = m + 1`. -/
def laurentTopCechDiff (R : Type u) [CommRing R] (m : ℕ) (d : ℤ) :
    laurentCechCochains R (m + 1) d m →ₗ[R] ((Fin (m + 1 + 1) → ℤ) →₀ R) :=
  (LinearMap.proj (R := R) (φ := fun _ : Finset (Fin (m + 1 + 1)) =>
      ((Fin (m + 1 + 1) → ℤ) →₀ R)) Finset.univ).comp
    ((laurentCechDiff R (m + 1)).comp (laurentCechCochains R (m + 1) d m).subtype)

/-- The last Čech differential as a sum over the omitted index. -/
@[simp]
theorem laurentTopCechDiff_apply {m : ℕ} (b : laurentCechCochains R (m + 1) d m) :
    laurentTopCechDiff R m d b = ∑ i : Fin (m + 1 + 1), Cech.cechSign Finset.univ i •
      (b : LaurentCochain R (m + 1)) (Finset.univ.erase i) :=
  rfl

/-- The index set complementary to `i` is the index set `{0, …, m+1}` with `i` deleted. -/
theorem coe_univ_erase (m : ℕ) (i : Fin (m + 1 + 1)) :
    ((Finset.univ.erase i : Finset (Fin (m + 1 + 1))) : Set (Fin (m + 1 + 1)))
      = ({i}ᶜ : Set (Fin (m + 1 + 1))) := by
  rw [Finset.coe_erase, Finset.coe_univ]
  exact (Set.compl_eq_univ_sdiff _).symm

/-- The image of the last Čech differential is that of `topCechDiff`. -/
theorem range_laurentTopCechDiff (R : Type u) [CommRing R] (m : ℕ) (d : ℤ) :
    LinearMap.range (laurentTopCechDiff R m d)
      = LinearMap.range (topCechDiff R (m + 1) d) := by
  rw [range_topCechDiff]
  refine le_antisymm ?_ (iSup_le fun i x hx => ?_)
  · rintro _ ⟨b, rfl⟩
    rw [laurentTopCechDiff_apply]
    refine Submodule.sum_mem _ fun i _ => zsmul_mem ?_ _
    refine le_iSup (fun j => twistChart R (m + 1) d ({j}ᶜ : Set (Fin (m + 1 + 1)))) i ?_
    rw [← coe_univ_erase m i]
    exact (mem_laurentCechCochains.1 b.2).1 _
  · have hcard : (Finset.univ.erase i).card = m + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      lia
    have hx' : Cech.cechSign Finset.univ i • x ∈ twistChart R (m + 1) d
        ((Finset.univ.erase i : Finset (Fin (m + 1 + 1))) : Set (Fin (m + 1 + 1))) := by
      rw [coe_univ_erase m i]
      exact zsmul_mem hx _
    refine ⟨⟨_, single_mem_laurentCechCochains hcard hx'⟩, ?_⟩
    rw [laurentTopCechDiff_apply]
    refine (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => ?_).trans ?_
    · have hne : Finset.univ.erase j ≠ Finset.univ.erase i := fun h =>
        hj (Finset.erase_injOn _ (Finset.mem_coe.2 (Finset.mem_univ j))
          (Finset.mem_coe.2 (Finset.mem_univ i)) h)
      exact (congrArg _ (Pi.single_eq_of_ne hne _)).trans (smul_zero _)
    · exact (congrArg _ (Pi.single_eq_same _ _)).trans (cechSign_smul_cechSign_smul _ i x)

end Vanishing

end DCAG.ProjectiveSpace.Cohomology

end
