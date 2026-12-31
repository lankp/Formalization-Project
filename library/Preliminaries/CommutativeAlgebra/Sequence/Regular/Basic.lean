/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Sequence/Regular/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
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
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.Algebra.AffineMonoid.UniqueSums
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Regular sequences

## Main results

* `regular_sequence_localize_away_of_atPrime`: let `M` be a finite module over a Noetherian ring `R`
  and `p` a prime. If the image of `x₁, …, x_r` in `R_p` is `M_p`-regular, then its image in `R_g`
  is `M_g`-regular for some `g ∉ p`.
* `RingTheory.Sequence.isWeaklyRegular_iff_forall_mul_mem`: a list in a ring is weakly regular if
  and only if each term is a nonzerodivisor modulo the preceding ones.
* `RingTheory.Sequence.IsRegular.map_mul_unit`: a regular sequence stays regular when each term is
  multiplied by the same unit.

## References

* [Stacks Project, Tag 061L](https://stacks.math.columbia.edu/tag/061L)
-/

@[expose] public section

add_to_stacks 00LF "an `M`-regular sequence" RingTheory.Sequence.IsRegular
add_to_sga "1 II 4.14" RingTheory.Sequence.IsRegular
add_to_ega "0 15.1.7" "nonzero quotient added" RingTheory.Sequence.IsRegular
add_to_stacks 00LF "its two conditions" RingTheory.Sequence.isRegular_iff
add_to_stacks 00LF
  RingTheory.Sequence.IsWeaklyRegular
add_to_ega "0 15.2.2" "special case" RingTheory.Sequence.IsWeaklyRegular
add_to_ega "IV 19.5.1" RingTheory.Sequence.IsWeaklyRegular
add_to_ega "0 15.1.7" "M-regular sequence" RingTheory.Sequence.IsWeaklyRegular
add_to_stacks 00LF "condition (1), unfolded" RingTheory.Sequence.isWeaklyRegular_iff
add_to_ega "0 15.1.7" "M-regular sequence" RingTheory.Sequence.isWeaklyRegular_iff

/-! ### Spreading out a regular sequence from a prime to a basic open -/

section Localization

open RingTheory.Sequence

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- For `x₁, …, x_r ∈ R` and a submonoid `S` of `R`, the isomorphism
`M_S/(x₁, …, x_r) M_S ≃ (M/(x₁, …, x_r) M)_S`. -/
noncomputable def LocalizedModule.quotientOfListSMulTopEquiv (S : Submonoid R) (M : Type*)
    [AddCommGroup M] [Module R M] (xs : List R) :
    (LocalizedModule S M ⧸ (Ideal.ofList (xs.map (algebraMap R (Localization S))) •
      (⊤ : Submodule (Localization S) (LocalizedModule S M)))) ≃ₗ[Localization S]
        LocalizedModule S (M ⧸ (Ideal.ofList xs • ⊤ : Submodule R M)) :=
  (Submodule.quotEquivOfEq _ _ (by
    rw [Submodule.localized, Submodule.localized'_smul, Submodule.localized'_top,
      Ideal.localized'_eq_map, Ideal.map_ofList])).trans (localizedQuotientEquiv S _)

/-- The image of `x₁, …, x_r` is weakly `M_S`-regular if and only if each `x_i` is a nonzerodivisor
on `(M/(x₁, …, x_{i-1}) M)_S`. -/
theorem RingTheory.Sequence.isWeaklyRegular_map_localization_iff (S : Submonoid R) (xs : List R) :
    IsWeaklyRegular (LocalizedModule S M) (xs.map (algebraMap R (Localization S))) ↔
      ∀ i (hi : i < xs.length), IsSMulRegular
        (LocalizedModule S (M ⧸ (Ideal.ofList (xs.take i) • ⊤ : Submodule R M))) xs[i] := by
  rw [isWeaklyRegular_iff]
  simp only [List.length_map, List.getElem_map]
  refine forall₂_congr fun i hi ↦ ?_
  rw [← List.map_take,
    (LocalizedModule.quotientOfListSMulTopEquiv S M (xs.take i)).isSMulRegular_congr,
    isSMulRegular_algebraMap_iff]

/-- If `a` is a nonzerodivisor on `N_p`, for a finite module `N` over a Noetherian ring, then there
is `g ∉ p` such that `a` is a nonzerodivisor on `N_h` for every multiple `h` of `g`. -/
private lemma exists_notMem_forall_dvd_isSMulRegular [IsNoetherianRing R] [Module.Finite R M]
    (p : Ideal R) [p.IsPrime] {a : R} (ha : IsSMulRegular (LocalizedModule p.primeCompl M) a) :
    ∃ g ∉ p, ∀ h, g ∣ h → IsSMulRegular (LocalizedModule (.powers h) M) a := by
  let K := LinearMap.ker (LinearMap.lsmul R M a)
  have hK : Subsingleton (LocalizedModule p.primeCompl K) := by
    refine LocalizedModule.subsingleton_iff.mpr fun m ↦ ?_
    have h0 : LocalizedModule.mkLinearMap p.primeCompl M m = 0 := ha <| by
      beta_reduce
      rw [← map_smul, smul_zero, show a • (m : M) = 0 from m.2, map_zero]
    obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff p.primeCompl _).mp h0
    exact ⟨s, s.2, Subtype.ext hs⟩
  obtain ⟨g, hg, hgK⟩ := LocalizedModule.exists_subsingleton_away (M := K) p
  refine ⟨g, hg, ?_⟩
  rintro _ ⟨b, rfl⟩
  refine isSMulRegular_iff_right_eq_zero_of_smul.mpr fun y hy ↦ ?_
  obtain ⟨⟨m, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective (.powers (g * b))
    (LocalizedModule.mkLinearMap (.powers (g * b)) M) y
  rw [Function.uncurry_apply_pair, ← IsLocalizedModule.mk'_smul, IsLocalizedModule.mk'_eq_zero,
    IsLocalizedModule.eq_zero_iff (.powers (g * b))] at hy
  obtain ⟨t, ht⟩ := hy
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := LocalizedModule.subsingleton_iff.mp hgK
    ⟨(t : R) • m, (smul_comm a (t : R) m).trans ht⟩
  rw [Function.uncurry_apply_pair, IsLocalizedModule.mk'_eq_zero,
    IsLocalizedModule.eq_zero_iff (.powers (g * b))]
  refine ⟨⟨(g * b) ^ k, k, rfl⟩ * t, ?_⟩
  have hk : g ^ k • (t : R) • m = 0 := congrArg Subtype.val hk
  change ((g * b) ^ k * (t : R)) • m = 0
  rw [mul_smul, mul_pow, mul_comm, mul_smul, hk, smul_zero]

/-- Let `M` be a finite module over a Noetherian ring `R` and `p` a prime. If the image of
`x₁, …, x_r` in `R_p` is `M_p`-regular, then there is `g ∉ p` such that its image in `R_h` is
`M_h`-regular for every multiple `h ∉ p` of `g`. -/
@[ega "0 15.2.4" "special case"]
theorem RingTheory.Sequence.IsRegular.exists_notMem_forall_dvd_isRegular [IsNoetherianRing R]
    [Module.Finite R M] (p : Ideal R) [p.IsPrime] {xs : List R}
    (hp : IsRegular (LocalizedModule p.primeCompl M)
      (xs.map (algebraMap R (Localization.AtPrime p)))) :
    ∃ g ∉ p, ∀ h ∉ p, g ∣ h → IsRegular (LocalizedModule (.powers h) M)
      (xs.map (algebraMap R (Localization.Away h))) := by
  have hreg := (isWeaklyRegular_map_localization_iff _ xs).mp hp.toIsWeaklyRegular
  choose! F hF hFreg using fun i hi ↦ exists_notMem_forall_dvd_isSMulRegular p (hreg i hi)
  refine ⟨∏ i ∈ Finset.range xs.length, F i, Submonoid.prod_mem p.primeCompl fun i hi ↦
    hF i (Finset.mem_range.mp hi), fun h hh hdvd ↦
      ⟨(isWeaklyRegular_map_localization_iff _ xs).mpr fun i hi ↦
        hFreg i hi h ((Finset.dvd_prod_of_mem F (Finset.mem_range.mpr hi)).trans hdvd),
        fun htop ↦ ?_⟩⟩
  have h1 := Submodule.Quotient.subsingleton_iff.mpr htop.symm
  have h2 :=
    (LocalizedModule.quotientOfListSMulTopEquiv (.powers h) M xs).symm.injective.subsingleton
  have h3 : Subsingleton (LocalizedModule p.primeCompl
      (M ⧸ (Ideal.ofList xs • ⊤ : Submodule R M))) := by
    rw [LocalizedModule.subsingleton_iff] at h2 ⊢
    exact fun m ↦ (h2 m).imp fun r hr ↦ ⟨Submonoid.powers_le.mpr hh hr.1, hr.2⟩
  have h4 := (LocalizedModule.quotientOfListSMulTopEquiv p.primeCompl M xs).injective.subsingleton
  exact hp.top_ne_smul (Submodule.Quotient.subsingleton_iff.mp h4).symm

/-- Regularity of a sequence over the localization at a prime spreads out to a localization away
from some element not in the prime. -/
@[stacks 061L]
theorem regular_sequence_localize_away_of_atPrime [IsNoetherianRing R] [Module.Finite R M]
    (p : Ideal R) [p.IsPrime] (xs : List R)
    (hp : IsRegular (LocalizedModule p.primeCompl M)
      (xs.map (algebraMap R (Localization.AtPrime p)))) :
    ∃ g ∈ p.primeCompl, IsRegular (LocalizedModule (Submonoid.powers g) M)
      (xs.map (algebraMap R (Localization.Away g))) := by
  obtain ⟨g, hg, h⟩ := hp.exists_notMem_forall_dvd_isRegular
  exact ⟨g, hg, h g hg dvd_rfl⟩

end Localization

open scoped Pointwise in
/-- An element of `M` lies in the pointwise scalar multiple `r • ⊤` exactly when it is
of the form `r • m`. -/
theorem mem_smul_top_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (r : R) (x : M) : x ∈ r • (⊤ : Submodule R M) ↔ ∃ m, r • m = x := by
  rw [Submodule.mem_smul_pointwise_iff_exists]
  simp

/-! ### Regular sequences in a ring -/

/-- The ideal generated by the list `List.ofFn f` is the span of the range of `f`. -/
theorem Ideal.ofList_ofFn {A : Type*} [Semiring A] {c : ℕ} (f : Fin c → A) :
    Ideal.ofList (List.ofFn f) = Ideal.span (Set.range f) :=
  congrArg Ideal.span (Set.ext fun x ↦ List.mem_ofFn' f x)

/-- The ideal generated by the first `i` terms of `List.ofFn f` is spanned by the `f j` with
`j < i`. -/
theorem Ideal.ofList_take_ofFn {A : Type*} [CommRing A] {c : ℕ} (f : Fin c → A) (i : ℕ) :
    Ideal.ofList ((List.ofFn f).take i) =
      Ideal.span (f '' ↑(Finset.univ.filter fun j : Fin c ↦ (j : ℕ) < i)) := by
  refine congrArg Ideal.span (Set.ext fun x ↦ ?_)
  simp only [Set.mem_ofPred_eq, List.mem_take_iff_getElem, List.getElem_ofFn, List.length_ofFn,
    Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, by lia⟩, by simp only; lia, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, by lia, rfl⟩

/-- In a ring, a list is weakly regular exactly when each of its terms is a nonzerodivisor modulo
the ideal generated by the preceding ones, read as a membership implication. -/
theorem RingTheory.Sequence.isWeaklyRegular_iff_forall_mul_mem {A : Type*} [CommRing A]
    (rs : List A) :
    RingTheory.Sequence.IsWeaklyRegular A rs ↔ ∀ i (h : i < rs.length) (y : A),
      rs[i] * y ∈ Ideal.ofList (rs.take i) → y ∈ Ideal.ofList (rs.take i) := by
  rw [RingTheory.Sequence.isWeaklyRegular_iff]
  refine forall₂_congr fun i h ↦ ?_
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  have key : ∀ y : A,
      (Submodule.Quotient.mk y : A ⧸ (Ideal.ofList (rs.take i) • ⊤ : Submodule A A)) = 0 ↔
      y ∈ Ideal.ofList (rs.take i) := fun y ↦ by
    rw [Submodule.Quotient.mk_eq_zero, smul_eq_mul, Ideal.mul_top]
  constructor
  · intro H y hy
    rw [← key]
    exact H _ (by rw [← Submodule.Quotient.mk_smul, key, smul_eq_mul]; exact hy)
  · intro H x hx
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul, key, smul_eq_mul] at hx
    rw [key]
    exact H y hx

/-- Multiplying every term of a list by a common unit does not change the ideal it generates. -/
theorem Ideal.ofList_map_mul_unit {A : Type*} [CommRing A] {u : A} (hu : IsUnit u) (rs : List A) :
    Ideal.ofList (rs.map (u * ·)) = Ideal.ofList rs := by
  refine le_antisymm (Ideal.span_le.2 fun x hx ↦ ?_) (Ideal.span_le.2 fun x hx ↦ ?_)
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span hy)
  · rw [SetLike.mem_coe, ← Ideal.unit_mul_mem_iff_mem _ hu]
    exact Ideal.subset_span (List.mem_map_of_mem hx)

/-- Multiplying every term of a regular sequence in a ring by a common unit keeps it regular. -/
theorem RingTheory.Sequence.IsRegular.map_mul_unit {A : Type*} [CommRing A] {rs : List A}
    (h : RingTheory.Sequence.IsRegular A rs) {u : A} (hu : IsUnit u) :
    RingTheory.Sequence.IsRegular A (rs.map (u * ·)) := by
  refine ⟨(RingTheory.Sequence.isWeaklyRegular_iff_forall_mul_mem _).2 fun i hi y hy ↦ ?_, ?_⟩
  · rw [List.length_map] at hi
    rw [← List.map_take, Ideal.ofList_map_mul_unit hu, List.getElem_map, mul_assoc,
      Ideal.unit_mul_mem_iff_mem _ hu] at hy
    rw [← List.map_take, Ideal.ofList_map_mul_unit hu]
    exact (RingTheory.Sequence.isWeaklyRegular_iff_forall_mul_mem _).1 h.toIsWeaklyRegular i hi y hy
  · rw [Ideal.ofList_map_mul_unit hu]
    exact h.top_ne_smul
