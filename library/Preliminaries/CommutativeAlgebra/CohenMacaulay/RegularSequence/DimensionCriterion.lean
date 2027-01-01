/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CohenMacaulay/RegularSequence/DimensionCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.ENatToNat
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.Depth.Criteria
import Preliminaries.CommutativeAlgebra.Depth.Dimension
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Criteria
public import Preliminaries.CommutativeAlgebra.Serre.Reduced
import Std.Tactic.BVDecide.Normalize.Prop
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.CommutativeAlgebra.Depth.Nakayama

/-!
# Regular sequences in a Cohen–Macaulay local ring

## Main results

* `Module.IsMaximalCohenMacaulay.isRegular_iff_ringKrullDim_add_length_eq_ringKrullDim`: in a
  Cohen–Macaulay local ring `R`, elements `x_1, …, x_c` of the maximal ideal form a regular sequence
  if and only if `dim R ⧸ (x_1, …, x_c) = dim R - c`; the sequence then extends to one of length
  `dim R`, and the quotients by its first members are Cohen–Macaulay.

## References

* [Stacks Project, Tag 02JN](https://stacks.math.columbia.edu/tag/02JN)
-/

@[expose] public section

namespace DCAG.CohenMacaulay.RegularSequence

open IsLocalRing RingTheory.Sequence Ideal Pointwise

/-- The dimension of the support of `R/I` as an `R`-module is the Krull dimension of the ring
`R/I`. -/
private lemma supportDim_quot_smul_top_eq_ringKrullDim {R : Type*} [CommRing R] (I : Ideal R) :
    Module.supportDim R (R ⧸ (I • ⊤ : Submodule R R)) = ringKrullDim (R ⧸ I) :=
  (Module.supportDim_eq_of_equiv (Submodule.quotEquivOfEq _ I (by simp))).trans
    (Module.supportDim_quotient_eq_ringKrullDim I)

/-- Cutting `M` by `x :: xs` is cutting it by `x` and then by `xs`, read on the dimension of the
support. -/
private lemma supportDim_quot_ofList_cons_smul_top {R : Type*} [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] (x : R) (xs : List R) :
    Module.supportDim R (M ⧸ (Ideal.ofList (x :: xs) • ⊤ : Submodule R M)) =
      Module.supportDim R
        (QuotSMulTop x M ⧸ (Ideal.ofList xs • ⊤ : Submodule R (QuotSMulTop x M))) :=
  Module.supportDim_eq_of_equiv (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M x xs)

/-- The dimension of the support of `M/xM` is the dimension of `Supp(M) ∩ V(x)`. -/
private lemma supportDim_quotSMulTop_eq_krullDim_inter {R : Type*} [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] [Module.Finite R M] (x : R) :
    Module.supportDim R (QuotSMulTop x M) =
      Order.krullDim (Module.support R M ∩ PrimeSpectrum.zeroLocus {x} :
        Set (PrimeSpectrum R)) := by
  rw [Module.supportDim, Module.support_quotSMulTop]

/-- Cutting a finite module by `c` elements of the maximal ideal drops the dimension of its support
by at most `c`. -/
private lemma supportDim_le_supportDim_quot_ofList_smul_top_add_length
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] (xs : List R)
    (hxs : ∀ x ∈ xs, x ∈ maximalIdeal R) :
    Module.supportDim R M ≤
      Module.supportDim R (M ⧸ (Ideal.ofList xs • ⊤ : Submodule R M)) + xs.length := by
  induction xs generalizing M with
  | nil =>
    have h := Module.supportDim_eq_of_equiv
      (Submodule.quotEquivOfEqBot (Ideal.ofList ([] : List R) • ⊤ : Submodule R M) (by simp))
    simp [h]
  | cons x xs ih =>
    calc Module.supportDim R M
        ≤ Module.supportDim R (QuotSMulTop x M) + 1 :=
          Module.supportDim_le_supportDim_quotSMulTop_succ (hxs x (by simp))
      _ ≤ (Module.supportDim R
            (QuotSMulTop x M ⧸ (Ideal.ofList xs • ⊤ : Submodule R (QuotSMulTop x M)))
              + xs.length) + 1 := by
          gcongr
          exact ih _ fun y hy ↦ hxs y (by simp [hy])
      _ = Module.supportDim R (M ⧸ (Ideal.ofList (x :: xs) • ⊤ : Submodule R M))
            + ((x :: xs).length : ℕ) := by
          rw [supportDim_quot_ofList_cons_smul_top, List.length_cons]; push_cast; ring

/-- Let `M` be a finite Cohen–Macaulay module over a Noetherian local ring. If
`dim(Supp(M) ∩ V(g)) = dim Supp(M) - 1`, then `g` is a nonzerodivisor on `M`. -/
@[ega "0 16.5.6" "b⇒a for r = 1"]
private lemma isSMulRegular_of_krullDim_inter_zeroLocus_succ_eq
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {M : Type*} [AddCommGroup M]
    [Module R M] [Module.Finite R M] (hM : Module.IsCohenMacaulayAtMaximalIdeal R M) {g : R}
    (hdim : Order.krullDim
        (Module.support R M ∩ PrimeSpectrum.zeroLocus {g} : Set (PrimeSpectrum R)) + 1 =
      Module.supportDim R M) :
    IsSMulRegular M g := by
  by_contra hreg
  obtain ⟨p, hp, hgp⟩ : ∃ p ∈ associatedPrimes R M, g ∈ p := by
    simpa using (biUnion_associatedPrimes_eq_compl_regular R M).ge hreg
  have := hp.isPrime
  have hsub : PrimeSpectrum.zeroLocus (p : Set R) ⊆
      Module.support R M ∩ PrimeSpectrum.zeroLocus {g} := fun q hq ↦ by
    refine ⟨?_, by simpa using hq hgp⟩
    rw [Module.support_eq_zeroLocus, ← Submodule.annihilator_top]
    exact fun r hr ↦ hq (hp.annihilator_le hr)
  have hle : (Module.depth R (maximalIdeal R) M : WithBot ℕ∞) ≤ Order.krullDim
      (Module.support R M ∩ PrimeSpectrum.zeroLocus {g} : Set (PrimeSpectrum R)) :=
    (Module.depth_le_ringKrullDim_quotient_of_mem_associatedPrimes hp).trans <|
      (ringKrullDim_quotient p).trans_le <|
        Order.krullDim_le_of_strictMono (Set.inclusion hsub) fun _ _ h ↦ h
  have hMeq : (Module.depth R (maximalIdeal R) M : WithBot ℕ∞) = Module.supportDim R M := hM
  have : Nontrivial M := by
    by_contra h
    have := not_nontrivial_iff_subsingleton.mp h
    exact not_isAssociatedPrime_of_subsingleton hp
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
    (Module.depth_lt_top R (maximalIdeal R) M (Module.maximalIdeal_smul_top_ne_top M)).ne
  rw [← hdim, ← hn] at hMeq
  rw [← hn] at hle
  generalize Order.krullDim
    (Module.support R M ∩ PrimeSpectrum.zeroLocus {g} : Set (PrimeSpectrum R)) = d at hle hMeq
  cases d with
  | bot => simp at hle
  | coe d => cases d with
    | top => exact ENat.natCast_ne_top n (WithBot.coe_injective hMeq)
    | coe d => norm_cast at hle hMeq; lia

/-- **Stacks 00N5.** Let `M` be a finite Cohen–Macaulay module over a Noetherian local ring, and let
`g ∈ 𝔪` with `dim(Supp(M) ∩ V(g)) = dim Supp(M) - 1`. Then `g` is a nonzerodivisor on `M`, `M/gM` is
Cohen–Macaulay, and `depth_𝔪(M/gM) + 1 = depth_𝔪(M)`. -/
@[stacks 00N5, ega "0 16.5.5" "partial", ega "0 16.5.6" "special case"]
private theorem isSMulRegular_and_quotSMulTop_and_depth_succ_eq
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {M : Type*} [AddCommGroup M]
    [Module R M] [Module.Finite R M] (hM : Module.IsCohenMacaulayAtMaximalIdeal R M) {g : R}
    (hg : g ∈ IsLocalRing.maximalIdeal R)
    (hdim : Order.krullDim
        (Module.support R M ∩ PrimeSpectrum.zeroLocus {g} : Set (PrimeSpectrum R)) + 1 =
      Module.supportDim R M) :
    IsSMulRegular M g ∧ Module.IsCohenMacaulayAtMaximalIdeal R (QuotSMulTop g M) ∧
      Module.depth R (IsLocalRing.maximalIdeal R) (QuotSMulTop g M) + 1 =
        Module.depth R (IsLocalRing.maximalIdeal R) M := by
  have hreg : IsSMulRegular M g := isSMulRegular_of_krullDim_inter_zeroLocus_succ_eq hM hdim
  have hdepth : Module.depth R (maximalIdeal R) (QuotSMulTop g M) + 1 =
      Module.depth R (maximalIdeal R) M :=
    (Module.depth_quotSMulTop_succ_eq_depth_and_exists_isRegular_append
      (maximalIdeal R) M).1 g hg hreg
  refine ⟨hreg, ?_, hdepth⟩
  have hsupp : Module.supportDim R (QuotSMulTop g M) + 1 = Module.supportDim R M :=
    Module.supportDim_quotSMulTop_succ_eq_supportDim hreg hg
  have hM' : (Module.depth R (maximalIdeal R) M : WithBot ℕ∞) = Module.supportDim R M := hM
  change ((Module.depth R (maximalIdeal R) (QuotSMulTop g M) : ℕ∞) : WithBot ℕ∞) =
    Module.supportDim R (QuotSMulTop g M)
  refine ENat.WithBot.add_one_cancel.mp ?_
  rw [hsupp, ← hM', ← hdepth]
  norm_cast

/-- If `M` is Cohen–Macaulay and `x₁, …, x_c ∈ 𝔪` cut the dimension of its support down by `c`, then
`x₁, …, x_c` is an `M`-regular sequence. -/
@[ega "0 16.5.7" "partial"]
private theorem isRegular_of_isCohenMacaulayAtMaximalIdeal
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {M : Type*} [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Nontrivial M]
    (hM : Module.IsCohenMacaulayAtMaximalIdeal R M) {xs : List R}
    (hxs : ∀ x ∈ xs, x ∈ maximalIdeal R)
    (hdim : Module.supportDim R (M ⧸ (Ideal.ofList xs • ⊤ : Submodule R M)) + xs.length ≤
      Module.supportDim R M) :
    IsRegular M xs := by
  induction xs generalizing M with
  | nil => exact IsRegular.nil R M
  | cons x xs ih =>
    have hx : x ∈ maximalIdeal R := hxs x (by simp)
    have hxs' : ∀ y ∈ xs, y ∈ maximalIdeal R := fun y hy ↦ hxs y (by simp [hy])
    have hnt : Nontrivial (QuotSMulTop x M) := nontrivial_quotSMulTop_of_mem_maximalIdeal M hx
    -- the total drop, read on `M/xM`
    have hlast : Module.supportDim R
          (QuotSMulTop x M ⧸ (Ideal.ofList xs • ⊤ : Submodule R (QuotSMulTop x M)))
            + (xs.length : WithBot ℕ∞) + 1 ≤ Module.supportDim R M := by
      refine le_trans (le_of_eq ?_) hdim
      rw [supportDim_quot_ofList_cons_smul_top, List.length_cons]; push_cast; ring
    -- the remaining `c - 1` elements drop the dimension by at most `c - 1`, so the first step
    -- drops it by exactly one
    have hstep : Module.supportDim R (QuotSMulTop x M) + 1 = Module.supportDim R M := by
      refine le_antisymm (le_trans ?_ hlast)
        (Module.supportDim_le_supportDim_quotSMulTop_succ hx)
      gcongr
      exact supportDim_le_supportDim_quot_ofList_smul_top_add_length _ xs hxs'
    -- Lemma 00N5 applied to `M` and `x`
    obtain ⟨hreg, hCM, -⟩ :=
      isSMulRegular_and_quotSMulTop_and_depth_succ_eq hM hx
        (by rw [← supportDim_quotSMulTop_eq_krullDim_inter M x]; exact hstep)
    refine IsRegular.cons hreg (ih hCM hxs' ?_)
    exact (ENat.WithBot.add_le_add_natCast_right_iff (c := 1)).mp
      (by simpa using hlast.trans_eq hstep.symm)

/-- A prefix of an `M`-regular sequence is an `M`-regular sequence. -/
private lemma isRegular_prefix {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (ts us : List R) (h : IsRegular M (ts ++ us)) : IsRegular M ts := by
  rw [isRegular_iff] at h ⊢
  refine ⟨((isWeaklyRegular_append_iff M ts us).mp h.1).1, fun hts ↦ h.2 (le_antisymm ?_ le_top)⟩
  exact hts.le.trans (Submodule.smul_mono_left (Ideal.span_mono (by simp +contextual)))

/-- The quotient of a local ring `R` by the ideal generated by an `R`-regular sequence is local,
and the quotient map is a local homomorphism. -/
private lemma isLocalRing_isLocalHom_quotient_ofList {R : Type*} [CommRing R] [IsLocalRing R]
    {ts : List R} (h : IsRegular R ts) :
    ∃ _ : IsLocalRing (R ⧸ Ideal.ofList ts), IsLocalHom (Ideal.Quotient.mk (Ideal.ofList ts)) := by
  have : Nontrivial (R ⧸ Ideal.ofList ts) :=
    Submodule.Quotient.nontrivial_iff.mpr fun hI ↦ h.top_ne_smul (by simp [hI])
  have hloc : IsLocalRing (R ⧸ Ideal.ofList ts) :=
    IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  exact ⟨hloc, IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective⟩

/-- If the maximal ideal of a Noetherian local ring `S` contains an `S`-regular sequence of length
at least `dim(S)`, then `S` is Cohen–Macaulay. -/
private lemma isMaximalCohenMacaulay_of_ringKrullDim_le_length {S : Type*} [CommRing S]
    [IsNoetherianRing S] [IsLocalRing S] {rs : List S} (hmem : ∀ r ∈ rs, r ∈ maximalIdeal S)
    (hreg : IsRegular S rs) (hle : ringKrullDim S ≤ (rs.length : WithBot ℕ∞)) :
    Module.IsMaximalCohenMacaulay S S := by
  change (Module.depth S (maximalIdeal S) S : WithBot ℕ∞) = ringKrullDim S
  refine le_antisymm ((Module.depth_le_supportDim S _ S
    (Module.maximalIdeal_smul_top_ne_top S)).trans_eq (Module.supportDim_self_eq_ringKrullDim S))
    (hle.trans ?_)
  exact_mod_cast Module.le_depth_of_isRegular (maximalIdeal S) hmem hreg

/-- If `ts ++ us` is an `R`-regular sequence and `us` lies in the maximal ideal of the local ring
`R`, then the images of `us` in `R/(ts)` form a regular sequence over that ring. -/
private lemma isRegular_map_quotient_of_isRegular_append {R : Type*} [CommRing R] [IsLocalRing R]
    (ts us : List R) (hus : ∀ r ∈ us, r ∈ maximalIdeal R) (h : IsRegular R (ts ++ us)) :
    IsRegular (R ⧸ Ideal.ofList ts) (us.map (Ideal.Quotient.mk (Ideal.ofList ts))) := by
  obtain ⟨_, _⟩ := isLocalRing_isLocalHom_quotient_ofList (isRegular_prefix ts us h)
  refine (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal
    (List.forall_mem_map.mpr fun r hr ↦ map_nonunit _ r (hus r hr))).mpr ?_
  rw [← Ideal.Quotient.algebraMap_eq]
  refine (isWeaklyRegular_map_algebraMap_iff _ _ _).mpr ?_
  refine (LinearEquiv.isWeaklyRegular_congr
    (Submodule.quotEquivOfEq (Ideal.ofList ts • ⊤) (Ideal.ofList ts) (by simp)) _).mp ?_
  exact ((isWeaklyRegular_append_iff R ts us).mp h.toIsWeaklyRegular).2

/-- Let `ts ++ us` be an `R`-regular sequence with `us` in the maximal ideal of the Noetherian local
ring `R` and with `(ts ++ us).length = dim(R)`. Then `R/(ts)` is a Cohen–Macaulay local ring of
dimension `dim(R) - ts.length`. -/
private theorem isMaximalCohenMacaulay_quotient_ofList {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (ts us : List R)
    (hus : ∀ r ∈ us, r ∈ maximalIdeal R) (h : IsRegular R (ts ++ us))
    (hlen : ((ts ++ us).length : WithBot ℕ∞) = ringKrullDim R) :
    ∃ _ : IsLocalRing (R ⧸ Ideal.ofList ts),
      Module.IsMaximalCohenMacaulay (R ⧸ Ideal.ofList ts) (R ⧸ Ideal.ofList ts) ∧
        ringKrullDim (R ⧸ Ideal.ofList ts) + ts.length = ringKrullDim R := by
  obtain ⟨hloc, _⟩ := isLocalRing_isLocalHom_quotient_ofList (isRegular_prefix ts us h)
  have hdim : ringKrullDim (R ⧸ Ideal.ofList ts) + ts.length = ringKrullDim R :=
    ringKrullDim_add_length_eq_ringKrullDim_of_isRegular ts (isRegular_prefix ts us h)
  refine ⟨hloc, isMaximalCohenMacaulay_of_ringKrullDim_le_length
    (List.forall_mem_map.mpr fun r hr ↦ map_nonunit _ r (hus r hr))
    (isRegular_map_quotient_of_isRegular_append ts us hus h) ?_, hdim⟩
  rw [List.length_map]
  refine (ENat.WithBot.add_le_add_natCast_right_iff (c := ts.length)).mp (le_of_eq ?_)
  rw [hdim, ← hlen, List.length_append]
  push_cast
  ring

open IsLocalRing in
/-- **Stacks 02JN.** Let `(R, 𝔪)` be a Noetherian local Cohen–Macaulay ring and let
`x₁, …, x_c ∈ 𝔪`. Then `x₁, …, x_c` is a regular sequence if and only if
`dim(R/(x₁, …, x_c)) + c = dim(R)`. In that case it extends to a regular sequence in `𝔪` of length
`dim(R)`, and each `R/(x₁, …, x_i)` is a Cohen–Macaulay local ring of dimension `dim(R) - i`. -/
@[stacks 02JN,
  ega "0 16.5.6" "M = R (CM local ring)",
  ega "0 16.5.5" "M = R; a) ⇔ b)",
  ega "0 16.5.7" "case M = R", sga "2 III 2.6" "M = R, CM local", ega "0 16.5.9" "special case"]
theorem
    _root_.Module.IsMaximalCohenMacaulay.isRegular_iff_ringKrullDim_add_length_eq_ringKrullDim
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (hR : Module.IsMaximalCohenMacaulay R R) (xs : List R)
    (hxs : ∀ x ∈ xs, x ∈ maximalIdeal R) :
    (RingTheory.Sequence.IsRegular R xs ↔
        ringKrullDim (R ⧸ Ideal.ofList xs) + xs.length = ringKrullDim R) ∧
      (RingTheory.Sequence.IsRegular R xs →
        (∃ ys : List R, (∀ y ∈ ys, y ∈ maximalIdeal R) ∧
            RingTheory.Sequence.IsRegular R (xs ++ ys) ∧
            ((xs ++ ys).length : WithBot ℕ∞) = ringKrullDim R) ∧
        ∀ i ≤ xs.length, ∃ _ : IsLocalRing (R ⧸ Ideal.ofList (xs.take i)),
          Module.IsMaximalCohenMacaulay (R ⧸ Ideal.ofList (xs.take i))
              (R ⧸ Ideal.ofList (xs.take i)) ∧
            ringKrullDim (R ⧸ Ideal.ofList (xs.take i)) + i = ringKrullDim R) := by
  have hCM : Module.IsCohenMacaulayAtMaximalIdeal R R :=
    Eq.trans hR (Module.supportDim_self_eq_ringKrullDim R).symm
  refine ⟨⟨ringKrullDim_add_length_eq_ringKrullDim_of_isRegular xs, fun h ↦
    isRegular_of_isCohenMacaulayAtMaximalIdeal hCM hxs (le_of_eq ?_)⟩, fun hreg ↦ ?_⟩
  · rwa [supportDim_quot_smul_top_eq_ringKrullDim, Module.supportDim_self_eq_ringKrullDim]
  obtain ⟨ys, hys, hysreg, hyslen⟩ :=
    (Module.depth_quotSMulTop_succ_eq_depth_and_exists_isRegular_append (maximalIdeal R) R).2
      (Module.maximalIdeal_smul_top_ne_top R) xs hxs hreg
  have hlen : ((xs ++ ys).length : WithBot ℕ∞) = ringKrullDim R :=
    .trans (by exact_mod_cast hyslen) hR
  refine ⟨⟨ys, hys, hysreg, hlen⟩, fun i hi ↦ ?_⟩
  have hsplit : xs ++ ys = xs.take i ++ (xs.drop i ++ ys) := by
    rw [← List.append_assoc, List.take_append_drop]
  obtain ⟨hloc, hCMi, hdim⟩ := isMaximalCohenMacaulay_quotient_ofList (xs.take i)
    (xs.drop i ++ ys)
    (fun r hr ↦ (List.mem_append.mp hr).elim (fun h ↦ hxs r (List.mem_of_mem_drop h)) (hys r))
    (hsplit ▸ hysreg) (hsplit ▸ hlen)
  exact ⟨hloc, hCMi, by rwa [List.length_take, min_eq_left hi] at hdim⟩

end DCAG.CohenMacaulay.RegularSequence
