/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/AdicCompletion/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute

/-!
# Adic completeness

## Main results

* `isAdicComplete_of_le_of_fg_of_isAdicComplete`: for ideals `I ⊆ J` with `I` finitely generated, a
  `J`-adically complete module is `I`-adically complete.
* `isAdicComplete_iff_of_pow_le`: ideals `I`, `J` with `I^c ⊆ J` and `J^d ⊆ I` give the same notion
  of completeness.
* `isAdicComplete_of_iInf_smul_eq_bot`: a finite module `M` over a complete ring is complete if
  `⋂ₙ IⁿM = 0`.

## References

* [Stacks Project, Tag 090T](https://stacks.math.columbia.edu/tag/090T)
* [Stacks Project, Tag 0319](https://stacks.math.columbia.edu/tag/0319)
* [Stacks Project, Tag 031B](https://stacks.math.columbia.edu/tag/031B)
-/

@[expose] public section

open AdicCompletion

/-- In a `J`-adically precomplete module, a series with terms `hₜ ∈ JᵗM` converges. -/
theorem exists_sum_range_smodEq {A : Type*} [CommRing A] {J : Ideal A} {M : Type*}
    [AddCommGroup M] [Module A M] [IsPrecomplete J M] (h : ℕ → M)
    (hh : ∀ t, h t ∈ J ^ t • (⊤ : Submodule A M)) :
    ∃ w, ∀ n, ∑ t ∈ Finset.range n, h t ≡ w [SMOD J ^ n • (⊤ : Submodule A M)] := by
  refine IsPrecomplete.prec ‹_› fun {m n} hmn ↦ ?_
  rw [SModEq.sub_mem, ← Finset.sum_range_add_sum_Ico _ hmn, sub_add_cancel_left, neg_mem_iff]
  exact Submodule.sum_mem _ fun t ht ↦
    Submodule.pow_smul_top_le J M (Finset.mem_Ico.1 ht).1 (hh t)

/-! ## Completeness for a smaller finitely generated ideal -/

open Submodule

/-- Decompose an element of `(span P) • N` (with `P` a finite set) as an explicit
finite sum `∑ p ∈ P, p • g p` with coefficients `g p ∈ N`. -/
theorem mem_span_smul_decomp {A : Type*} [CommRing A] (P : Finset A)
    {M : Type*} [AddCommGroup M] [Module A M]
    (N : Submodule A M) (y : M) (hy : y ∈ (Ideal.span (P : Set A)) • N) :
    ∃ g : A → M, (∀ p ∈ P, g p ∈ N) ∧ y = ∑ p ∈ P, p • g p := by
  refine Submodule.smul_induction_on hy ?_ ?_
  · intro r hr n hn
    rw [Ideal.span, Submodule.mem_span_finset] at hr
    obtain ⟨c, _, hc⟩ := hr
    refine ⟨fun p ↦ c p • n, fun p _ ↦ N.smul_mem _ hn, ?_⟩
    rw [← hc, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro p _
    rw [smul_smul, smul_eq_mul, mul_comm (c p) p]
  · rintro x z ⟨gx, hgx, hx⟩ ⟨gz, hgz, hz⟩
    refine ⟨fun p ↦ gx p + gz p, fun p hp ↦ N.add_mem (hgx p hp) (hgz p hp), ?_⟩
    rw [hx, hz, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [smul_add]

/-- Let `A` be a (commutative, unital) ring, and let `I ⊆ J ⊆ A` be ideals. If `M` is `J`-adically
complete and `I` is a finitely generated ideal, then `M` is `I`-adically complete. -/
@[stacks 090T, ega "0 7.2.3" "special case", ega "0 7.2.4" "Case M = A"]
theorem isAdicComplete_of_le_of_fg_of_isAdicComplete
    {A : Type*} [CommRing A] {I J : Ideal A} (hIJ : I ≤ J)
    {M : Type*} [AddCommGroup M] [Module A M]
    (hM : IsAdicComplete J M) (hI : I.FG) :
    IsAdicComplete I M := by
  have mono (n : ℕ) : I ^ n • (⊤ : Submodule A M) ≤ J ^ n • ⊤ :=
    Submodule.smul_mono_left (pow_le_pow_left' hIJ n)
  refine { haus' := fun x hx ↦ hM.haus x fun n ↦ (hx n).mono (mono n), prec' := fun f hf ↦ ?_ }
  obtain ⟨L, hL⟩ := hM.prec fun hmn ↦ (hf hmn).mono (mono _)
  refine ⟨L, fun k ↦ ?_⟩
  obtain ⟨P, hP⟩ := hI.pow (n := k)
  have hdecomp (t : ℕ) : ∃ h : A → M, (∀ p ∈ P, h p ∈ I ^ t • (⊤ : Submodule A M)) ∧
      f (k + (t + 1)) - f (k + t) = ∑ p ∈ P, p • h p := by
    refine mem_span_smul_decomp P _ _ ?_
    rw [hP, ← Submodule.mul_smul, ← pow_add]
    exact SModEq.sub_mem.1 (hf (Nat.le_succ (k + t))).symm
  choose h hh hsum using hdecomp
  have hw (p : A) (hp : p ∈ P) : ∃ w, ∀ n, ∑ t ∈ Finset.range n, h t p ≡ w
      [SMOD J ^ n • (⊤ : Submodule A M)] :=
    exists_sum_range_smodEq (h · p) fun t ↦ mono t (hh t p hp)
  choose! w hw using hw
  have hLf : L - f k = ∑ p ∈ P, p • w p := by
    refine sub_eq_zero.1 (hM.haus _ fun n ↦ SModEq.zero.2 (SModEq.sub_mem.1 ?_))
    have hn : f (k + n) - f k = ∑ p ∈ P, p • ∑ t ∈ Finset.range n, h t p := by
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      exact (Finset.sum_range_sub (fun t ↦ f (k + t)) n).symm.trans
        (Finset.sum_congr rfl fun t _ ↦ hsum t)
    exact (((hL (k + n)).symm.mono (Submodule.pow_smul_top_le J M (Nat.le_add_left n k))).sub
      .rfl).trans (hn ▸ SModEq.sum fun p hp ↦ (hw p hp n).smul p)
  refine (SModEq.sub_mem.2 ?_).symm
  rw [hLf]
  exact Submodule.sum_mem _ fun p hp ↦
    Submodule.smul_mem_smul (hP ▸ Submodule.subset_span hp) Submodule.mem_top

/-! ## Ideals that define the same topology -/

namespace DCAG.AdicCompletionComparison

open AdicCompletion

/-- The submodule inclusion `I^(c*n) M ⊆ J^n M` coming from `I^c ⊆ J`. -/
theorem pow_mul_smul_top_le {R : Type*} [CommRing R] (I J : Ideal R)
    {c : ℕ} (hIJ : I ^ c ≤ J)
    (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) :
    (I ^ (c * n)) • (⊤ : Submodule R M) ≤ (J ^ n) • ⊤ :=
  Submodule.smul_mono (by rw [pow_mul]; exact pow_le_pow_left' hIJ n) le_rfl

/-- Hausdorffness transfers along `J^d ⊆ I`. -/
theorem isHausdorff_of_pow_le {R : Type*} [CommRing R] (I J : Ideal R)
    {d : ℕ} (hJI : J ^ d ≤ I)
    (M : Type*) [AddCommGroup M] [Module R M] (h : IsHausdorff I M) :
    IsHausdorff J M := by
  refine ⟨fun x hx ↦ h.haus x (fun n ↦ ?_)⟩
  rw [SModEq.zero]
  have hxn := hx (d * n)
  rw [SModEq.zero] at hxn
  exact pow_mul_smul_top_le J I hJI M n hxn

/-- Precompleteness transfers under same-topology hypotheses. -/
theorem isPrecomplete_of_pow_le {R : Type*} [CommRing R] (I J : Ideal R)
    {c d : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hIJ : I ^ c ≤ J) (hJI : J ^ d ≤ I)
    (M : Type*) [AddCommGroup M] [Module R M] (h : IsPrecomplete I M) :
    IsPrecomplete J M := by
  refine ⟨fun f hf ↦ ?_⟩
  obtain ⟨L, hL⟩ := h.prec (f := fun n ↦ f (d * n)) fun hmn ↦
    SModEq.mono (pow_mul_smul_top_le J I hJI M _) (hf (Nat.mul_le_mul_left d hmn))
  refine ⟨L, fun n ↦ ?_⟩
  have h1 : f n ≡ f (d * (c * n)) [SMOD J ^ n • (⊤ : Submodule R M)] :=
    hf ((Nat.le_mul_of_pos_left n hc).trans (Nat.le_mul_of_pos_left _ hd))
  exact h1.trans (SModEq.mono (pow_mul_smul_top_le I J hIJ M n) (hL (c * n)))

end DCAG.AdicCompletionComparison

/-- Under the hypotheses `I^c ⊆ J` and `J^d ⊆ I` (with `c, d > 0`), an `R`-module `M` is
`I`-adically complete if and only if it is `J`-adically complete. -/
@[stacks 0319 "in particular"]
theorem isAdicComplete_iff_of_pow_le
    {R : Type*} [CommRing R] (I J : Ideal R)
    {c d : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hIJ : I ^ c ≤ J) (hJI : J ^ d ≤ I)
    (M : Type*) [AddCommGroup M] [Module R M] :
    IsAdicComplete I M ↔ IsAdicComplete J M := by
  constructor
  · intro h
    have := DCAG.AdicCompletionComparison.isHausdorff_of_pow_le I J hJI M h.toIsHausdorff
    have := DCAG.AdicCompletionComparison.isPrecomplete_of_pow_le I J hc hd hIJ hJI M
      h.toIsPrecomplete
    exact ⟨⟩
  · intro h
    have := DCAG.AdicCompletionComparison.isHausdorff_of_pow_le J I hIJ M h.toIsHausdorff
    have := DCAG.AdicCompletionComparison.isPrecomplete_of_pow_le J I hd hc hJI hIJ M
      h.toIsPrecomplete
    exact ⟨⟩

/-! ## Completeness of a finite module over a complete ring -/

/-- A finite module `M` over an `I`-adically complete ring `R` is itself `I`-adically
complete as soon as `⋂ₙ IⁿM = 0`. -/
@[stacks 031B]
theorem isAdicComplete_of_iInf_smul_eq_bot
    {R : Type*} [CommRing R] (I : Ideal R)
    {M : Type*} [AddCommGroup M] [Module R M]
    [IsAdicComplete I R] [Module.Finite R M]
    (h : ⨅ n : ℕ, (I ^ n • (⊤ : Submodule R M)) = ⊥) :
    IsAdicComplete I M := by
  have hHaus : IsHausdorff I M := by
    constructor
    intro x hx
    have hmem : x ∈ ⨅ n : ℕ, (I ^ n • (⊤ : Submodule R M)) := by
      rw [Submodule.mem_iInf]
      intro n
      have := hx n
      rw [SModEq.sub_mem] at this
      simpa using this
    rw [h] at hmem
    simpa using hmem
  have hsurj : Function.Surjective (AdicCompletion.of I M) := by
    have hR : Function.Surjective (AdicCompletion.of I R) :=
      (AdicCompletion.of_bijective I R).surjective
    have hT := AdicCompletion.ofTensorProduct_surjective_of_finite I M
    intro y
    obtain ⟨t, rfl⟩ := hT y
    induction t using TensorProduct.inductionOn with
    | tmul r m =>
        obtain ⟨s, rfl⟩ := hR r
        refine ⟨s • m, ?_⟩
        rw [AdicCompletion.ofTensorProduct_tmul]
        exact (AdicCompletion.ext_iff.mpr (congrFun rfl))
    | add x z hx hz =>
        obtain ⟨a, ha⟩ := hx
        obtain ⟨b, hb⟩ := hz
        refine ⟨a + b, ?_⟩
        rw [map_add, map_add, ha, hb]
  have hPre : IsPrecomplete I M := AdicCompletion.of_surjective_iff.mp hsurj
  exact @IsAdicComplete.mk _ _ _ _ _ _ hHaus hPre

add_to_stacks 0317 "`M → M^` is an isomorphism" AdicCompletion.of_bijective_iff
