/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/RegularLocalRing/MaximalCohenMacaulay.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.SpanRankOperations
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.Regular.Free
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.Depth.AlgebraMap
public import Preliminaries.CommutativeAlgebra.Depth.Criteria
public import Preliminaries.CommutativeAlgebra.Depth.Dimension
public import Preliminaries.CommutativeAlgebra.Depth.Nakayama
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Maximal Cohen–Macaulay modules over a regular local ring

## Main results

* `quotient_isRegularLocalRing`: if `R` is a regular local ring and `x ∈ 𝔪 ∖ 𝔪²`, then `R ⧸ (x)` is
  a regular local ring of dimension `dim R - 1`.
* `isDomain_of_isRegularLocalRing_aux`: a regular local ring is a domain.
* `Module.IsMaximalCohenMacaulay.free_of_isRegularLocalRing`: a finite maximal Cohen–Macaulay module
  over a regular local ring is free.

## References

* [Stacks Project, Tag 00NT](https://stacks.math.columbia.edu/tag/00NT)
-/

@[expose] public section

open IsLocalRing

universe u v

namespace DCAG.RegularLocalRing.SpanFinrank

/-- Let `π : R →+* S` be a surjection of local rings with `R` Noetherian, and let `x ∈ 𝔪_R ∖ 𝔪_R²`
be killed by `π`. Then `𝔪_S` needs at least one generator fewer than `𝔪_R`. -/
theorem spanFinrank_maximalIdeal_succ_le_of_surjective
    {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsNoetherianRing R]
    [IsLocalRing S] (π : R →+* S) (hπ : Function.Surjective π)
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2)
    (hker : π x = 0) :
    (maximalIdeal S).spanFinrank + 1 ≤ (maximalIdeal R).spanFinrank := by
  let _ := π.toAlgebra
  have : IsLocalHom (algebraMap R S) := .of_surjective _ hπ
  rw [← spanFinrank_maximalIdeal_add_finrank_eq_of_surjective (R := R) (S := S) hπ]
  refine Nat.add_le_add_left (Module.finrank_pos_iff_exists_ne_zero.2
    ⟨⟨toCotangentSpace R ⟨x, hx⟩, Submodule.mem_map_of_mem (RingHom.mem_ker.2 hker)⟩,
      fun h ↦ hx2 ?_⟩) _
  exact ((maximalIdeal R).toCotangent_eq_zero ⟨x, hx⟩).1 (congrArg Subtype.val h)

/-- A surjective map between Noetherian local rings with equal embedding dimension has no linear
relation in its kernel: the kernel is contained in the square of the maximal ideal. -/
theorem ker_le_maximalIdeal_sq_of_surjective_of_spanFinrank_eq
    {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R]
    [IsNoetherianRing R] [IsLocalRing S]
    (π : R →+* S) (hπ : Function.Surjective π)
    (hd : (maximalIdeal R).spanFinrank = (maximalIdeal S).spanFinrank) :
    RingHom.ker π ≤ maximalIdeal R ^ 2 := by
  intro x hx
  by_contra hx2
  have hdrop := spanFinrank_maximalIdeal_succ_le_of_surjective π hπ
    (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top π) hx) hx2 (RingHom.mem_ker.mp hx)
  lia

end DCAG.RegularLocalRing.SpanFinrank

section

open scoped Pointwise in
/-- `x • ⊤ = (x)` for the ideal `⊤` of a ring. -/
theorem smul_top_eq_span_singleton {R : Type*} [CommRing R] (x : R) :
    (x • (⊤ : Ideal R) : Ideal R) = Ideal.span {x} := by
  ext y; simp [Submodule.mem_smul_pointwise_iff_exists, Ideal.mem_span_singleton,
    dvd_iff_exists_eq_mul_left, eq_comm, mul_comm]

open scoped Pointwise in
/-- `dim R ≤ dim (R ⧸ (x)) + 1` for an element `x` of the maximal ideal of a Noetherian local
ring. -/
@[ega "0 16.3.4" "special case"]
theorem ringKrullDim_le_quotient_span_singleton_succ
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {x : R}
    (hx : x ∈ maximalIdeal R) :
    ringKrullDim R ≤ ringKrullDim (R ⧸ Ideal.span {x}) + 1 := by
  have h := ringKrullDim_le_ringKrullDim_quotSMulTop_succ (R := R) hx
  rwa [smul_top_eq_span_singleton] at h

/-- Let `R` be a regular local ring and `x ∈ 𝔪 ∖ 𝔪²`. Then `R ⧸ (x)` is a regular local ring of
dimension `dim R - 1`. -/
@[ega "0 17.1.7" "r=1: a'⇒b", ega "0 17.1.8" "b ⇒ a"]
theorem quotient_isRegularLocalRing
    (R : Type*) [CommRing R] [IsRegularLocalRing R]
    (x : R) (hx : x ∈ maximalIdeal R) (hx2 : x ∉ (maximalIdeal R) ^ 2) :
    IsRegularLocalRing (R ⧸ Ideal.span {x}) ∧
      ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R := by
  have : Nontrivial (R ⧸ Ideal.span {x}) :=
    Ideal.Quotient.nontrivial_iff.mpr (Ideal.span_singleton_ne_top (mem_nonunits_iff.mp hx))
  have : IsLocalRing (R ⧸ Ideal.span {x}) :=
    IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have hsucc : ((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank : WithBot ℕ∞) + 1
      ≤ ringKrullDim R := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal]
    exact_mod_cast
      DCAG.RegularLocalRing.SpanFinrank.spanFinrank_maximalIdeal_succ_le_of_surjective
        (Ideal.Quotient.mk (Ideal.span {x})) Ideal.Quotient.mk_surjective hx hx2 (by simp)
  have hle := ringKrullDim_le_quotient_span_singleton_succ hx
  have hreg : IsRegularLocalRing (R ⧸ Ideal.span {x}) :=
    .of_spanFinrank_maximalIdeal_le _
      (ENat.WithBot.add_le_add_natCast_right_iff.mp (by exact_mod_cast hsucc.trans hle))
  exact ⟨hreg, le_antisymm (by rwa [← IsRegularLocalRing.spanFinrank_maximalIdeal]) hle⟩

/-- Let `R` be a Noetherian local ring of positive dimension and `S` a finite set of primes that
does not contain `𝔪`. Then some `x ∈ 𝔪 ∖ 𝔪²` lies in no member of `S`. -/
private theorem exists_mem_maximalIdeal_notMem_sq_of_finite_primes
    (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (hdim : ringKrullDim R ≠ 0)
    (S : Set (Ideal R)) (hSfin : S.Finite)
    (hprime : ∀ p ∈ S, p.IsPrime) (hne : ∀ p ∈ S, p ≠ maximalIdeal R) :
    ∃ x ∈ maximalIdeal R, x ∉ (maximalIdeal R) ^ 2 ∧ ∀ p ∈ S, x ∉ p := by
  set m := maximalIdeal R with hm
  by_contra h
  push Not at h
  have hsub : (m : Set R) ⊆ ⋃ i ∈ insert (m ^ 2) S, (id i : Ideal R) := by
    intro x hx
    by_cases hx2 : x ∈ m ^ 2
    · exact Set.mem_biUnion (Set.mem_insert _ _) hx2
    · obtain ⟨p, hp, hxp⟩ := h x hx hx2
      exact Set.mem_biUnion (Set.mem_insert_of_mem _ hp) hxp
  obtain ⟨i, hi, hle⟩ := (Ideal.subset_union_prime_finite (hSfin.insert _) (m ^ 2) (m ^ 2)
    fun i hi hne' _ ↦ hprime i (hi.resolve_left hne')).mp hsub
  rcases hi with rfl | hi
  · have hle' := Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (IsLocalRing.maximalIdeal_le_jacobson ⊥)
      (show m ≤ ⊥ ⊔ m • m by rwa [bot_sup_eq, smul_eq_mul, ← pow_two])
    exact hdim (ringKrullDim_eq_zero_of_isField
      (isField_iff_maximalIdeal_eq.mpr (le_bot_iff.mp hle')))
  · have := hprime i hi
    exact hne i hi (le_antisymm (IsLocalRing.le_maximalIdeal_of_isPrime i) hle)

/-- If `x` lies in no minimal prime of a Noetherian local ring `R` and `(x)` is prime, then `R` is a
domain. -/
private theorem isDomain_of_span_singleton_isPrime
    (R : Type*) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (x : R) (hxmin : ∀ p ∈ minimalPrimes R, x ∉ p)
    (hxprime : (Ideal.span {x}).IsPrime) : IsDomain R := by
  obtain ⟨q, hqmin, hqle⟩ :=
    Ideal.exists_minimalPrimes_le (J := Ideal.span {x}) (I := ⊥) bot_le
  have hqprime : q.IsPrime := hqmin.left.left
  have hxm : x ∈ maximalIdeal R :=
    IsLocalRing.le_maximalIdeal_of_isPrime (Ideal.span {x}) (Ideal.mem_span_singleton_self x)
  have hqsmul : q ≤ maximalIdeal R • q := by
    intro y hy
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp (hqle hy)
    rw [mul_comm]
    exact Submodule.smul_mem_smul hxm ((hqprime.mem_or_mem hy).resolve_right (hxmin q hqmin))
  have hbot : q = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _
    (IsNoetherian.noetherian _) hqsmul (IsLocalRing.maximalIdeal_le_jacobson ⊥)
  have : (⊥ : Ideal R).IsPrime := hbot ▸ hqprime
  exact IsDomain.of_bot_isPrime R

/-- A regular local ring of dimension `0` is a field. -/
private theorem isField_of_ringKrullDim_eq_zero (R : Type*) [CommRing R] [IsRegularLocalRing R]
    (hd : ringKrullDim R = 0) : IsField R := by
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal] at hd
  exact isField_iff_maximalIdeal_eq.mpr
    ((Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian _)).mp
      (by exact_mod_cast hd))

/-- A regular local ring of dimension `n` is a domain. -/
@[ega "0 17.1.3"]
theorem isDomain_of_isRegularLocalRing_aux :
    ∀ (n : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R],
      ringKrullDim R = (n : WithBot ℕ∞) → IsDomain R := by
  intro n
  induction n with
  | zero => exact fun R _ _ hd ↦ (isField_of_ringKrullDim_eq_zero R hd).isDomain
  | succ n ih =>
    intro R _ _ hd
    have hdim : ringKrullDim R ≠ 0 := by
      rw [hd]; exact_mod_cast n.succ_ne_zero
    obtain ⟨x, hx, hx2, hxmin⟩ := exists_mem_maximalIdeal_notMem_sq_of_finite_primes R hdim _
      (minimalPrimes.finite_of_isNoetherianRing R) (fun p hp ↦ hp.1.1) <| by
        rintro p hp rfl
        rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
          Ideal.height_eq_zero_iff.mpr hp] at hdim
        exact hdim rfl
    obtain ⟨hreg, hdimq⟩ := quotient_isRegularLocalRing R x hx hx2
    have := ih (R ⧸ Ideal.span {x})
      (ENat.WithBot.add_one_cancel.mp (by rw [hdimq, hd, Nat.cast_succ]))
    exact isDomain_of_span_singleton_isPrime R x hxmin
      ((Ideal.Quotient.isDomain_iff_prime (Ideal.span {x})).mp this)

/-- Let `M` be a finite module over a Noetherian local ring `R`. If `𝔪` contains an `M`-regular
sequence of length at least `dim R`, then `M` is maximal Cohen–Macaulay. -/
theorem Module.IsMaximalCohenMacaulay.of_isRegular {R : Type*} [CommRing R]
    [IsLocalRing R] {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] {rs : List R}
    (hmem : ∀ r ∈ rs, r ∈ maximalIdeal R) (hreg : RingTheory.Sequence.IsRegular M rs)
    (hle : ringKrullDim R ≤ (rs.length : WithBot ℕ∞)) : Module.IsMaximalCohenMacaulay R M := by
  have : Nontrivial M := hreg.nontrivial
  exact le_antisymm ((Module.depth_le_supportDim R _ M
      (Module.maximalIdeal_smul_top_ne_top M)).trans (Module.supportDim_le_ringKrullDim R M))
    (hle.trans (WithBot.coe_le_coe.mpr (Module.le_depth_of_isRegular _ hmem hreg)))

/-- Let `M` be a finite maximal Cohen–Macaulay module over a Noetherian local ring `R` and let
`x ∈ 𝔪` be a nonzerodivisor on `M` with `dim (R ⧸ (x)) + 1 = dim R`. Then `M ⧸ xM` is a maximal
Cohen–Macaulay module over `R ⧸ (x)`. -/
private theorem isMaximalCohenMacaulay_quotSMulTop {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hM : Module.IsMaximalCohenMacaulay R M) {x : R} (hx : x ∈ maximalIdeal R)
    (hreg : IsSMulRegular M x) [IsLocalRing (R ⧸ Ideal.span {x})]
    (hdim : ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R) :
    Module.IsMaximalCohenMacaulay (R ⧸ Ideal.span {x}) (QuotSMulTop x M) := by
  have hmap := IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk (Ideal.span {x}))
    Ideal.Quotient.mk_surjective
  have h := (Module.depth_quotSMulTop_succ_eq_depth_and_exists_isRegular_append
    (maximalIdeal R) M).1 x hx hreg
  rw [Module.depth_eq_depth_map_algebraMap (B := R ⧸ Ideal.span {x})
    Ideal.Quotient.mk_surjective, Ideal.Quotient.algebraMap_eq, hmap] at h
  rw [Module.IsMaximalCohenMacaulay, ← h, ← hdim] at hM
  exact ENat.WithBot.add_one_cancel.mp (by exact_mod_cast hM)

/-- A finite maximal Cohen–Macaulay module over a regular local ring of dimension `n` is free. -/
private theorem free_of_isMaximalCohenMacaulay_aux :
    ∀ (n : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R]
      (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M],
      Module.IsMaximalCohenMacaulay R M → ringKrullDim R = (n : WithBot ℕ∞) →
        Module.Free R M := by
  intro n
  induction n with
  | zero =>
    intro R _ _ M _ _ _ _ hd
    let := (isField_of_ringKrullDim_eq_zero R hd).toField
    exact Module.Free.of_divisionRing R M
  | succ n ih =>
    intro R _ _ M _ _ _ hM hd
    have hdim : ringKrullDim R ≠ 0 := by
      rw [hd]; exact_mod_cast n.succ_ne_zero
    obtain ⟨r, hr, hrreg⟩ :=
      DCAG.Depth.ModNonzerodivisor.exists_mem_isSMulRegular_of_depth_ne_zero (maximalIdeal R)
        (M := M) fun h ↦ hdim (by rw [← hM, h]; rfl)
    have hmem (y : R) : IsSMulRegular M y ↔ ∀ p ∈ associatedPrimes R M, y ∉ p := by
      simpa using (Set.ext_iff.mp (biUnion_associatedPrimes_eq_compl_regular R M) y).not.symm
    obtain ⟨x, hx, hx2, hxM⟩ := exists_mem_maximalIdeal_notMem_sq_of_finite_primes R hdim _
      (associatedPrimes.finite R M) (fun p hp ↦ hp.isPrime)
      fun p hp hpm ↦ (hmem r).mp hrreg p hp (hpm ▸ hr)
    have hxreg := (hmem x).mpr hxM
    obtain ⟨hreg, hdimq⟩ := quotient_isRegularLocalRing R x hx hx2
    have := Module.finitePresentation_of_finite R M
    have := Module.Finite.of_restrictScalars_finite R (R ⧸ Ideal.span {x}) (QuotSMulTop x M)
    refine (Module.free_quotSMulTop_iff_free R M
      (IsLocalRing.maximalIdeal_le_jacobson ⊥ hx) hxreg).mp
        (ih _ _ (isMaximalCohenMacaulay_quotSMulTop hM hx hxreg hdimq) ?_)
    exact ENat.WithBot.add_one_cancel.mp (by rw [hdimq, hd, Nat.cast_succ])

/-- **Stacks 00NT.** A finite maximal Cohen–Macaulay module over a regular local ring is free. -/
@[stacks 00NT, ega "0 17.3.5" "(i), sufficiency", ega "IV 6.1.5" "special case"]
theorem Module.IsMaximalCohenMacaulay.free_of_isRegularLocalRing
    {R : Type*} [CommRing R] [IsRegularLocalRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hM : Module.IsMaximalCohenMacaulay R M) : Module.Free R M :=
  free_of_isMaximalCohenMacaulay_aux _ R M hM IsRegularLocalRing.spanFinrank_maximalIdeal.symm

end
