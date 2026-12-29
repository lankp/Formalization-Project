/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/AssociatedPrime/MinimalPrimes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Support

/-!
# Minimal primes over `𝔭 + (x)`

## Main results

* `exists_mem_associatedPrimes_quotSMulTop_pow_of_mem_minimalPrimes`: for a finite module `M` over a
  Noetherian ring, `𝔭 ∈ Ass(M)` and a minimal prime `𝔮` over `𝔭 + (x)`, `𝔮` is associated to
  `M ⧸ xⁿM` for some `n ≥ 1`.

## References

* [Stacks Project, Tag 0CN5](https://stacks.math.columbia.edu/tag/0CN5)
-/

@[expose] public section

namespace DCAG.AssociatedPrimes.PowerQuotient

open Submodule

open scoped Pointwise

/-- **Artin–Rees, in the form used by Stacks 0CN5.** For a finite module `M` over a Noetherian
ring, an element `x : R` and a submodule `N ⊆ M`, there is an `n > 0` with `xⁿM ∩ N ⊆ xN`. -/
private theorem exists_pos_smul_pow_top_inf_le_smul {R M : Type*} [CommRing R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] (x : R)
    (N : Submodule R M) :
    ∃ n : ℕ, 0 < n ∧ (x ^ n) • (⊤ : Submodule R M) ⊓ N ≤ x • N := by
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul (Ideal.span {x}) (M := M) N
  refine ⟨k + 1, k.succ_pos, ?_⟩
  calc (x ^ (k + 1)) • (⊤ : Submodule R M) ⊓ N
      = (Ideal.span {x} : Ideal R) ^ (k + 1) • (⊤ : Submodule R M) ⊓ N := by
        rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    _ = Ideal.span {x} • ((Ideal.span {x} : Ideal R) ^ k • (⊤ : Submodule R M) ⊓ N) := by
        rw [hk (k + 1) k.le_succ, Nat.add_sub_cancel_left, pow_one]
    _ ≤ Ideal.span {x} • N := Submodule.smul_mono le_rfl inf_le_right
    _ = x • N := Submodule.ideal_span_singleton_smul x N

/-- If `Ann(m) ⊆ 𝔭` and `N' ∩ R·m ⊆ x·(R·m)`, then the annihilator of the image of `m` in `M/N'`
is contained in `𝔭 + (x)`: an `a` killing that image has `a • m ∈ N' ∩ R·m`, hence
`a • m = x • (c • m)`, and then `a - xc` kills `m`. -/
private theorem annihilator_span_singleton_mkQ_le_sup {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {p : Ideal R} {x : R} {m : M} {N' : Submodule R M}
    (hpm : (Submodule.span R {m}).annihilator ≤ p)
    (hN' : N' ⊓ Submodule.span R {m} ≤ x • Submodule.span R {m}) :
    (Submodule.span R {N'.mkQ m}).annihilator ≤ p + Ideal.span {x} := by
  intro a ha
  rw [Submodule.mem_annihilator_span_singleton] at ha
  have hmemN' : a • m ∈ N' := by
    rwa [← Submodule.ker_mkQ N', LinearMap.mem_ker, map_smul]
  have hmem := hN' ⟨hmemN', Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self m)⟩
  obtain ⟨s, hs, hxs⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hs
  have hsub : a - x * c ∈ p :=
    hpm (Submodule.mem_annihilator_span_singleton _ _ |>.mpr
      (by rw [sub_smul, ← smul_smul, hxs, sub_self]))
  have hx : x * c ∈ Ideal.span {x} := Ideal.mem_span_singleton'.mpr ⟨c, mul_comm c x⟩
  simpa [Ideal.add_eq_sup] using Submodule.add_mem_sup hsub hx

/-- If the annihilator of a single element `y` of an `R`-module `N` lies between `𝔭 + (xⁿ)` and
`𝔭 + (x)`, then every minimal prime `𝔮` over `𝔭 + (x)` is an associated prime of `N`.

Indeed `R·y` is finite, so its support is `V(Ann(y))`, and the two bounds say precisely that `𝔮`
is minimal in that support: Stacks 05BV then puts `𝔮` in `Ass(R·y) ⊆ Ass(N)`. -/
private theorem mem_associatedPrimes_of_annihilator_span_singleton_squeeze {R N : Type*}
    [CommRing R] [IsNoetherianRing R] [AddCommGroup N] [Module R N] {p q : Ideal R} {x : R}
    {n : ℕ} (y : N) (hq : q ∈ (p + Ideal.span {x}).minimalPrimes)
    (hp : p ≤ (Submodule.span R {y}).annihilator)
    (hxn : x ^ n ∈ (Submodule.span R {y}).annihilator)
    (hle : (Submodule.span R {y}).annihilator ≤ p + Ideal.span {x}) :
    q ∈ associatedPrimes R N := by
  have : Module.Finite R ↥(Submodule.span R {y}) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton y)
  have hmin : Minimal (· ∈ Module.support R ↥(Submodule.span R {y}))
      (⟨q, hq.isPrime⟩ : PrimeSpectrum R) := by
    refine ⟨Module.mem_support_iff_of_finite.mpr (hle.trans hq.le), fun P hP hPq => ?_⟩
    have hPJ := Module.mem_support_iff_of_finite.mp hP
    refine hq.2 ⟨P.2, ?_⟩ hPq
    rw [Ideal.add_eq_sup, sup_le_iff]
    exact ⟨hp.trans hPJ,
      (Ideal.span_singleton_le_iff_mem _).mpr (P.2.mem_of_pow_mem n (hPJ hxn))⟩
  exact associatedPrimes.subset_of_injective (f := (Submodule.span R {y}).subtype)
    (Submodule.injective_subtype _) (Module.mem_associatedPrimes_of_minimal_mem_support hmin)

/-- **A minimal prime over `𝔭 + (x)` is an associated prime of `M/xⁿM`.** Let `R` be a
Noetherian ring, `M` a finite `R`-module and `x ∈ R`. If `𝔭` is an associated prime of `M` and
`𝔮` is a minimal prime over `𝔭 + (x)`, then `𝔮` is an associated prime of `M/xⁿM` for some
`n ≥ 1`.

The source states this for `x` in the maximal ideal of a Noetherian local ring; neither
restriction is used, and `x ∉ 𝔪` makes `𝔭 + (x) = ⊤`, which has no minimal primes. -/
@[stacks 0CN5 "Stated over an arbitrary Noetherian ring for an arbitrary `x`: the source's \
  locality is unused, and `x ∈ 𝔪` is implied to the extent it matters by `𝔮` being a minimal \
  prime over `𝔭 + (x)`."]
public theorem _root_.exists_mem_associatedPrimes_quotSMulTop_pow_of_mem_minimalPrimes {R : Type*}
    [CommRing R] [IsNoetherianRing R] {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (x : R) {p q : Ideal R} (hp : p ∈ associatedPrimes R M)
    (hq : q ∈ (p + Ideal.span {x}).minimalPrimes) :
    ∃ n : ℕ, 0 < n ∧ q ∈ associatedPrimes R (QuotSMulTop (x ^ n) M) := by
  obtain ⟨-, m, hm⟩ := isAssociatedPrime_iff.mp hp
  rw [Submodule.bot_colon'] at hm
  obtain ⟨n, hn, hAR⟩ := exists_pos_smul_pow_top_inf_le_smul x (Submodule.span R {m})
  refine ⟨n, hn, mem_associatedPrimes_of_annihilator_span_singleton_squeeze (n := n)
    (((x ^ n) • (⊤ : Submodule R M)).mkQ m) hq ?_ ?_
    (annihilator_span_singleton_mkQ_le_sup hm.ge hAR)⟩
  · intro a ha
    rw [Submodule.mem_annihilator_span_singleton, ← map_smul,
      (Submodule.mem_annihilator_span_singleton _ _).mp (hm.le ha), map_zero]
  · rw [Submodule.mem_annihilator_span_singleton, ← map_smul, ← LinearMap.mem_ker,
      Submodule.ker_mkQ]
    exact Submodule.smul_mem_pointwise_smul m (x ^ n) ⊤ Submodule.mem_top

end DCAG.AssociatedPrimes.PowerQuotient

@[expose] public section

end
