/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CohenMacaulay/RegularSequence/DimensionCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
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

/-- The dimension of the support of `M/xM` is the dimension of `Supp(M) ∩ V(x)`. This is the shape
in which Lemma 00N5 states its hypothesis. -/
private lemma supportDim_quotSMulTop_eq_krullDim_inter {R : Type*} [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] [Module.Finite R M] (x : R) :
    Module.supportDim R (QuotSMulTop x M) =
      Order.krullDim (Module.support R M ∩ PrimeSpectrum.zeroLocus {x} :
        Set (PrimeSpectrum R)) := by
  rw [Module.supportDim, Module.support_quotSMulTop]

/-- Cutting a finite module by `c` elements of the maximal ideal drops the dimension of its
support by at most `c`. This is the iterate of Lemma 00KW,
`Module.supportDim_le_supportDim_quotSMulTop_succ`. -/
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
          exact ih _ fun y hy => hxs y (by simp [hy])
      _ = Module.supportDim R (M ⧸ (Ideal.ofList (x :: xs) • ⊤ : Submodule R M))
            + ((x :: xs).length : ℕ) := by
          rw [supportDim_quot_ofList_cons_smul_top, List.length_cons]; push_cast; ring

/-- Adding `1` is injective on `WithBot ℕ∞`: it fixes `⊥` and `⊤` and shifts the finite values. -/
private lemma add_one_left_injective {x y : WithBot ℕ∞} (h : x + 1 = y + 1) : x = y := by
  rcases eq_or_ne x ⊥ with hx | hx
  · subst hx
    simp only [WithBot.bot_add] at h
    rcases eq_or_ne y ⊥ with hy | hy
    · exact hy.symm
    · exact absurd h.symm (by simp [WithBot.add_eq_bot, hy])
  · rcases eq_or_ne y ⊥ with hy | hy
    · subst hy
      simp only [WithBot.bot_add] at h
      exact absurd h (by simp [WithBot.add_eq_bot, hx])
    · lift x to ℕ∞ using hx
      lift y to ℕ∞ using hy
      rw [show ((1 : WithBot ℕ∞)) = ((1 : ℕ∞) : WithBot ℕ∞) from rfl, ← WithBot.coe_add,
        ← WithBot.coe_add, WithBot.coe_eq_coe] at h
      rcases eq_or_ne x ⊤ with hxt | hxt
      · subst hxt
        simp only [top_add] at h
        rcases eq_or_ne y ⊤ with hyt | hyt
        · rw [hyt]
        · lift y to ℕ using hyt
          exact absurd h.symm (by simp)
      · lift x to ℕ using hxt
        rcases eq_or_ne y ⊤ with hyt | hyt
        · subst hyt; simp only [top_add] at h; exact absurd h (by simp)
        · lift y to ℕ using hyt
          norm_cast at h ⊢
          omega

/-- In `ℕ∞` the inequality `y + 1 ≤ y` forces `y = ⊤`. -/
private lemma enat_eq_top_of_add_one_le {y : ℕ∞} (h : y + 1 ≤ y) : y = ⊤ := by
  rcases eq_or_ne y ⊤ with h1 | h1
  · exact h1
  · lift y to ℕ using h1
    exfalso
    rw [show ((1 : ℕ∞)) = ((1 : ℕ) : ℕ∞) from rfl, ← Nat.cast_add, Nat.cast_le] at h
    omega

/-- The Krull dimension of a subset of a preorder is monotone in the subset. -/
private lemma krullDim_mono {α : Type*} [Preorder α] {s t : Set α} (h : s ⊆ t) :
    Order.krullDim s ≤ Order.krullDim t :=
  Order.krullDim_le_of_strictMono (Set.inclusion h) (fun _ _ hab => hab)

/-- Part (a) of Stacks 00N5, and the whole content of the lemma: if `M` is a finite
Cohen-Macaulay module over a Noetherian local ring and `g ∈ R` cuts the dimension of the support
of `M` down by exactly one, then `g` is a nonzerodivisor on `M`. Membership of `g` in the maximal
ideal is not needed. -/
@[ega "0 16.5.6" "b⇒a for r = 1"]
private lemma isSMulRegular_of_krullDim_inter_zeroLocus_succ_eq
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {M : Type*} [AddCommGroup M]
    [Module R M] [Module.Finite R M] (hM : Module.IsCohenMacaulayAtMaximalIdeal R M) {g : R}
    (hdim : Order.krullDim
        (Module.support R M ∩ PrimeSpectrum.zeroLocus {g} : Set (PrimeSpectrum R)) + 1 =
      Module.supportDim R M) :
    IsSMulRegular M g := by
  by_contra hreg
  -- An element that is not a nonzerodivisor lies in some associated prime `p` of `M`.
  have hmem : g ∈ ⋃ p ∈ associatedPrimes R M, (p : Set R) := by
    rw [biUnion_associatedPrimes_eq_compl_regular]; exact hreg
  obtain ⟨p, hp, hgp⟩ := Set.mem_iUnion₂.mp hmem
  have hpP : p.IsPrime := hp.isPrime
  have hann : Module.annihilator R M ≤ p := by
    rw [← Submodule.annihilator_top]; exact hp.annihilator_le
  set S : Set (PrimeSpectrum R) := Module.support R M ∩ PrimeSpectrum.zeroLocus {g} with hS
  -- `V(p)` sits inside `Supp(M) ∩ V(g)`, and contains `p` itself.
  have hsub : (PrimeSpectrum.zeroLocus (p : Set R) : Set (PrimeSpectrum R)) ⊆ S := by
    intro q hq
    rw [PrimeSpectrum.mem_zeroLocus] at hq
    refine ⟨?_, ?_⟩
    · rw [Module.support_eq_zeroLocus]
      exact fun r hr => hq (hann hr)
    · exact fun r hr => by rw [Set.mem_singleton_iff.mp hr]; exact hq hgp
  have hmemS : (⟨p, hpP⟩ : PrimeSpectrum R) ∈ S := hsub (by simp)
  have hnonempty : Nonempty S := ⟨⟨_, hmemS⟩⟩
  have hbot : Order.krullDim S ≠ ⊥ := by
    have h0 := Order.krullDim_nonneg (α := S)
    intro h; rw [h] at h0; simp at h0
  -- Ischebeck's bound, transported along `V(p) ⊆ Supp(M) ∩ V(g)`.
  have hle : (Module.depth R (maximalIdeal R) M : WithBot ℕ∞) ≤ Order.krullDim S := by
    refine le_trans (Module.depth_le_ringKrullDim_quotient_of_mem_associatedPrimes hp) ?_
    rw [ringKrullDim_quotient]
    exact krullDim_mono hsub
  have hMeq : (Module.depth R (maximalIdeal R) M : WithBot ℕ∞) = Module.supportDim R M := hM
  rw [← hdim] at hMeq
  obtain ⟨x, hx⟩ := WithBot.ne_bot_iff_exists.mp hbot
  rw [← hx] at hle hMeq
  have hx1 : x + 1 ≤ x := by
    rw [hMeq, show ((1 : WithBot ℕ∞)) = ((1 : ℕ∞) : WithBot ℕ∞) from rfl, ← WithBot.coe_add,
      WithBot.coe_le_coe] at hle
    exact hle
  -- So `dim(Supp(M) ∩ V(g)) = ⊤`, forcing `depth_𝔪(M) = ⊤`, which Nakayama and 0AUJ forbid.
  have hxtop : x = ⊤ := enat_eq_top_of_add_one_le hx1
  have hnt : Nontrivial M := by
    rcases subsingleton_or_nontrivial M with hs | hs
    · exact absurd hp not_isAssociatedPrime_of_subsingleton
    · exact hs
  have hsm : maximalIdeal R • (⊤ : Submodule R M) ≠ ⊤ := fun h =>
    Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      (IsLocalRing.maximalIdeal_le_jacobson _) h.symm
  have hlt := Module.depth_lt_top R (maximalIdeal R) M hsm
  rw [hxtop] at hMeq
  have htop : Module.depth R (maximalIdeal R) M = ⊤ := by
    apply WithBot.coe_injective (α := ℕ∞)
    rw [hMeq, show ((1 : WithBot ℕ∞)) = ((1 : ℕ∞) : WithBot ℕ∞) from rfl, ← WithBot.coe_add]
    norm_num
  exact absurd htop hlt.ne

/-- **Stacks 00N5.** Let `R` be a Noetherian local ring with maximal ideal `𝔪`, let `M` be a
finite Cohen-Macaulay `R`-module (Definition 00N3) and let `g ∈ 𝔪` be such that
`dim(Supp(M) ∩ V(g)) = dim Supp(M) - 1`. Then `g` is a nonzerodivisor on `M`, the module `M/gM` is
again Cohen-Macaulay, and `depth_𝔪(M/gM) + 1 = depth_𝔪(M)`.

The whole content is the regularity of `g`, which is
`isSMulRegular_of_krullDim_inter_zeroLocus_succ_eq`; given it, the depth drops by one by Lemma
090R(1) and the dimension of the support drops by one by
`Module.supportDim_quotSMulTop_succ_eq_supportDim`, and cancelling the `+ 1`s turns
Cohen-Macaulayness of `M` into Cohen-Macaulayness of `M/gM`. -/
@[ega "0 16.5.5" "partial", ega "0 16.5.6" "special case"]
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
  refine add_one_left_injective ?_
  rw [hsupp, ← hM', ← hdepth]
  norm_cast

/-- **Proposition 00N6 at `M` a Cohen–Macaulay module, the implication `←` of Lemma 02JN.** If
`M` is Cohen–Macaulay and `x₁, …, x_c ∈ 𝔪` cut the dimension of its support down by `c`, then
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
    have hxs' : ∀ y ∈ xs, y ∈ maximalIdeal R := fun y hy => hxs y (by simp [hy])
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

/-- A prefix of an `M`-regular sequence is an `M`-regular sequence: weak regularity is inherited
by `isWeaklyRegular_append_iff`, and the quotient stays nonzero because a larger ideal cuts more
away. -/
private lemma isRegular_prefix {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (ts us : List R) (h : IsRegular M (ts ++ us)) : IsRegular M ts := by
  rw [isRegular_iff] at h ⊢
  refine ⟨((isWeaklyRegular_append_iff M ts us).mp h.1).1, fun hts => h.2 (le_antisymm ?_ le_top)⟩
  exact hts.le.trans (Submodule.smul_mono_left (Ideal.span_mono (by simp +contextual)))

/-- The quotient of a local ring `R` by the ideal generated by an `R`-regular sequence is local,
and the quotient map is a local homomorphism. -/
private lemma isLocalRing_isLocalHom_quotient_ofList {R : Type*} [CommRing R] [IsLocalRing R]
    {ts : List R} (h : IsRegular R ts) :
    ∃ _ : IsLocalRing (R ⧸ Ideal.ofList ts), IsLocalHom (Ideal.Quotient.mk (Ideal.ofList ts)) := by
  have : Nontrivial (R ⧸ Ideal.ofList ts) :=
    Submodule.Quotient.nontrivial_iff.mpr fun hI => h.top_ne_smul (by simp [hI])
  have hloc : IsLocalRing (R ⧸ Ideal.ofList ts) :=
    IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  exact ⟨hloc, IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective⟩

/-- **A Noetherian local ring with a long enough regular sequence is Cohen–Macaulay.** If `rs` is
an `S`-regular sequence in the maximal ideal of `S` with `dim(S) ≤ rs.length`, then `S` is
Cohen–Macaulay; the reverse inequality `depth ≤ dim` is Lemma 00LK. -/
private lemma isMaximalCohenMacaulay_of_ringKrullDim_le_length {S : Type*} [CommRing S]
    [IsNoetherianRing S] [IsLocalRing S] {rs : List S} (hmem : ∀ r ∈ rs, r ∈ maximalIdeal S)
    (hreg : IsRegular S rs) (hle : ringKrullDim S ≤ (rs.length : WithBot ℕ∞)) :
    Module.IsMaximalCohenMacaulay S S := by
  change (Module.depth S (maximalIdeal S) S : WithBot ℕ∞) = ringKrullDim S
  refine le_antisymm ((Module.depth_le_supportDim S _ S
    (Module.maximalIdeal_smul_top_ne_top S)).trans_eq (Module.supportDim_self_eq_ringKrullDim S))
    (hle.trans ?_)
  exact_mod_cast Module.le_depth_of_isRegular (maximalIdeal S) hmem hreg

/-- **The tail of a regular sequence is regular over the quotient by its initial segment.** If
`ts ++ us` is an `R`-regular sequence and `us` lies in the maximal ideal of the local ring `R`,
then the images of `us` in `R/(ts)` form a regular sequence over that ring. -/
private lemma isRegular_map_quotient_of_isRegular_append {R : Type*} [CommRing R] [IsLocalRing R]
    (ts us : List R) (hus : ∀ r ∈ us, r ∈ maximalIdeal R) (h : IsRegular R (ts ++ us)) :
    IsRegular (R ⧸ Ideal.ofList ts) (us.map (Ideal.Quotient.mk (Ideal.ofList ts))) := by
  obtain ⟨_, _⟩ := isLocalRing_isLocalHom_quotient_ofList (isRegular_prefix ts us h)
  refine (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal
    (List.forall_mem_map.mpr fun r hr => map_nonunit _ r (hus r hr))).mpr ?_
  rw [← Ideal.Quotient.algebraMap_eq]
  refine (isWeaklyRegular_map_algebraMap_iff _ _ _).mpr ?_
  refine (LinearEquiv.isWeaklyRegular_congr
    (Submodule.quotEquivOfEq (Ideal.ofList ts • ⊤) (Ideal.ofList ts) (by simp)) _).mp ?_
  exact ((isWeaklyRegular_append_iff R ts us).mp h.toIsWeaklyRegular).2

/-- **The quotients of a maximal regular sequence are Cohen–Macaulay.** Let `ts ++ us` be an
`R`-regular sequence with `us` in the maximal ideal of the Noetherian local ring `R` and with
`(ts ++ us).length = dim(R)`. Then `R/(ts)` is a Cohen–Macaulay local ring of dimension
`dim(R) - ts.length`. -/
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
    (List.forall_mem_map.mpr fun r hr => map_nonunit _ r (hus r hr))
    (isRegular_map_quotient_of_isRegular_append ts us hus h) ?_, hdim⟩
  rw [List.length_map]
  refine (ENat.WithBot.add_le_add_natCast_right_iff (c := ts.length)).mp (le_of_eq ?_)
  rw [hdim, ← hlen, List.length_append]
  push_cast
  ring

open IsLocalRing in
/-- **Regular sequences in a Cohen–Macaulay local ring are those cutting out the right
dimension.** Let `(R, 𝔪)` be a Noetherian local Cohen–Macaulay ring and let `xs = x₁, …, x_c` be
a list of elements of `𝔪`. Then `xs` is a regular sequence if and only if
`dim(R/(x₁, …, x_c)) + c = dim(R)`, and in that case `xs` extends by elements of `𝔪` to a regular
sequence of length `dim(R)` and each `R/(x₁, …, x_i)` is a Cohen–Macaulay local ring of dimension
`dim(R) - i`. The source's subtraction is moved to the other side of the equations, Krull
dimensions being valued in `WithBot ℕ∞`. -/
@[stacks 02JN "`R` Cohen–Macaulay is `Module.IsMaximalCohenMacaulay R R` (Definition 00NF at \
  `M = R`, equal to Definition 00N8 by `Module.supportDim_self_eq_ringKrullDim`); the source's \
  `dim(R/(x₁, …, x_i)) = dim(R) - i` is stated additively, as in \
  `ringKrullDim_add_length_eq_ringKrullDim_of_isRegular`; the extension is an append, and the \
  local ring structures on the quotients are existentially bound.",
  ega "0 16.5.6" "M = R (CM local ring)",
  ega "0 16.5.5" "M = R; a) ⇔ b)",
  ega "0 16.5.7" "case M = R", sga "2 III 2.6" "M = R, CM local", ega "0 16.5.9" "special case"]
public theorem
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
  have hdepthR : (Module.depth R (maximalIdeal R) R : WithBot ℕ∞) = ringKrullDim R := hR
  have hCM : Module.IsCohenMacaulayAtMaximalIdeal R R := by
    change (Module.depth R (maximalIdeal R) R : WithBot ℕ∞) = Module.supportDim R R
    rw [Module.supportDim_self_eq_ringKrullDim]
    exact hdepthR
  refine ⟨⟨ringKrullDim_add_length_eq_ringKrullDim_of_isRegular xs, fun h => ?_⟩, fun hreg => ?_⟩
  · refine isRegular_of_isCohenMacaulayAtMaximalIdeal hCM hxs (le_of_eq ?_)
    rw [supportDim_quot_smul_top_eq_ringKrullDim, Module.supportDim_self_eq_ringKrullDim]
    exact h
  -- extend `xs` to a regular sequence of length `depth_𝔪(R) = dim(R)` (Lemma 090R)
  obtain ⟨ss, hssmem, hssreg, hsslen⟩ :=
    (Module.depth_quotSMulTop_succ_eq_depth_and_exists_isRegular_append (maximalIdeal R) R).2
      (Module.maximalIdeal_smul_top_ne_top R) xs hxs hreg
  have hsslen' : ((xs ++ ss).length : WithBot ℕ∞) = ringKrullDim R := by
    rw [← hdepthR]; exact_mod_cast hsslen
  refine ⟨⟨ss, hssmem, hssreg, hsslen'⟩, fun i hi => ?_⟩
  -- `xs.take i` and the tail `xs.drop i ++ ss` of the extension
  have hsplit : xs ++ ss = xs.take i ++ (xs.drop i ++ ss) := by
    rw [← List.append_assoc, List.take_append_drop]
  obtain ⟨hloc, hCMS, hdimS⟩ := isMaximalCohenMacaulay_quotient_ofList (xs.take i)
    (xs.drop i ++ ss)
    (fun r hr => (List.mem_append.mp hr).elim (fun h => hxs r (List.mem_of_mem_drop h)) (hssmem r))
    (hsplit ▸ hssreg) (by rw [← hsplit]; exact hsslen')
  exact ⟨hloc, hCMS, by rwa [List.length_take, min_eq_left hi] at hdimS⟩

end DCAG.CohenMacaulay.RegularSequence

@[expose] public section

end

end
