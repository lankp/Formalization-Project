/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/HilbertSamuel/Function.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Nakayama
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Hilbert functions over a Noetherian local ring

Let `I` be an ideal of definition of a Noetherian local ring `R` and let `M` be a finite `R`-module.

## Main definitions

* `DCAG.HilbertSamuel.charFn`, `DCAG.HilbertSamuel.hilbertFn`: the functions
  `χ_{I,M}(n) = length_R (M / I^(n+1) M)` and `φ_{I,M}(n) = length_R (I^n M / I^(n+1) M)`, with
  values in `ℕ∞`.
* `DCAG.HilbertSamuel.hilbertSamuelFunction`: the function `χ_{I,M}` with values in `ℕ`.
* `DCAG.HilbertSamuel.IsHilbertSamuelPoly`: a polynomial over `ℚ` agrees with it for large `n`.

## Main results

* `DCAG.HilbertSamuel.exists_charFn_eq_and_hilbertFn_eq`: the behaviour of both functions in short
  exact sequences.
* `DCAG.HilbertSamuel.degree_sub_lt`: a submodule of finite colength of a module of infinite length
  has the same Hilbert–Samuel polynomial up to terms of lower degree.

## References

* [Stacks Project, Tag 00K6](https://stacks.math.columbia.edu/tag/00K6)
* [Stacks Project, Tag 00KB](https://stacks.math.columbia.edu/tag/00KB)
-/

@[expose] public section

/-! ### Rational polynomials at large natural numbers -/

namespace Polynomial

open Filter

/-- A polynomial of positive degree with nonnegative leading coefficient is not eventually
bounded above on `ℕ`. -/
theorem not_eventually_eval_le_of_degree_pos {r : ℚ[X]} (hr : 0 < r.degree)
    (hlc : 0 ≤ r.leadingCoeff) (c : ℚ) : ¬ ∀ᶠ n : ℕ in atTop, r.eval (n : ℚ) ≤ c := fun h ↦ by
  obtain ⟨n, h₁, h₂⟩ := (((tendsto_atTop_of_leadingCoeff_nonneg r hr hlc).comp
    tendsto_natCast_atTop_atTop).eventually_gt_atTop c |>.and h).exists
  exact (h₁.trans_le h₂).false

/-- If `p(n) ≤ q(n) + c` for large `n` and the leading coefficient of `p` is nonnegative, then
`deg p ≤ deg q`. -/
theorem degree_le_of_eventually_eval_le_add {p q : ℚ[X]} {c : ℚ}
    (h : ∀ᶠ n : ℕ in atTop, p.eval (n : ℚ) ≤ q.eval (n : ℚ) + c)
    (hq : q ≠ 0) (hp : 0 ≤ p.leadingCoeff) : p.degree ≤ q.degree := by
  by_contra hlt
  push Not at hlt
  refine not_eventually_eval_le_of_degree_pos (r := p - q) (c := c) ?_ ?_ ?_
  · rw [degree_sub_eq_left_of_degree_lt hlt]
    exact (zero_le_degree_iff.mpr hq).trans_lt hlt
  · rwa [leadingCoeff_sub_of_degree_lt hlt]
  · filter_upwards [h] with n hn
    rw [eval_sub]
    linarith

/-- If `p(n) ≤ q(n) + c` for large `n` and `p` and `q` have the same positive degree, then the
leading coefficient of `p` is at most that of `q`. -/
theorem leadingCoeff_le_of_eventually_eval_le_add {p q : ℚ[X]} {c : ℚ}
    (h : ∀ᶠ n : ℕ in atTop, p.eval (n : ℚ) ≤ q.eval (n : ℚ) + c)
    (hdeg : p.degree = q.degree) (hpd : 0 < p.degree) : p.leadingCoeff ≤ q.leadingCoeff := by
  by_contra hlt
  push Not at hlt
  have hlc := leadingCoeff_sub_of_degree_eq hdeg hlt.ne'
  have hpos : 0 < p.natDegree := natDegree_pos_iff_degree_pos.mpr hpd
  refine not_eventually_eval_le_of_degree_pos (r := p - q) (c := c) ?_ ?_ ?_
  · refine natDegree_pos_iff_degree_pos.mp (hpos.trans_le (le_natDegree_of_ne_zero ?_))
    rw [coeff_sub, coeff_natDegree, natDegree_eq_of_degree_eq hdeg, coeff_natDegree]
    exact sub_ne_zero.mpr hlt.ne'
  · rw [hlc]
    linarith
  · filter_upwards [h] with n hn
    rw [eval_sub]
    linarith

/-- A polynomial eventually nonnegative on `ℕ` has nonnegative leading coefficient. -/
theorem leadingCoeff_nonneg_of_eventually_eval_nonneg {p : ℚ[X]}
    (h : ∀ᶠ n : ℕ in atTop, 0 ≤ p.eval (n : ℚ)) : 0 ≤ p.leadingCoeff := by
  rcases lt_or_ge (0 : WithBot ℕ) p.degree with hdeg | hdeg
  · refine not_lt.mp fun hneg ↦ ?_
    refine not_eventually_eval_le_of_degree_pos (r := -p) (c := 0) (by rwa [degree_neg])
      (by rw [leadingCoeff_neg]; linarith) ?_
    filter_upwards [h] with n hn
    simpa using hn
  · obtain ⟨n, hn⟩ := h.exists
    rw [eq_C_of_degree_le_zero hdeg] at hn ⊢
    simpa using hn

/-- The degree of `p(X - c)` is that of `p`. -/
theorem degree_comp_X_sub_C (p : ℚ[X]) (c : ℚ) : (p.comp (X - C c)).degree = p.degree := by
  rw [degree_comp (by simp), degree_X_sub_C, mul_one]

/-- The leading coefficient of `p(X - c)` is that of `p`. -/
theorem leadingCoeff_comp_X_sub_C (p : ℚ[X]) (c : ℚ) :
    (p.comp (X - C c)).leadingCoeff = p.leadingCoeff := by
  rw [leadingCoeff_comp (by simp), leadingCoeff_X_sub_C, one_pow, mul_one]

end Polynomial

/-! ### Lengths of quotients -/

section Length

variable {R : Type*} [CommRing R] {M' M M'' : Type*} [AddCommGroup M'] [Module R M']
  [AddCommGroup M] [Module R M] [AddCommGroup M''] [Module R M'']

namespace Module

/-- If `A ≤ B`, then `length (M ⧸ B) ≤ length (M ⧸ A)`. -/
theorem length_quotient_antitone {A B : Submodule R M} (h : A ≤ B) :
    Module.length R (M ⧸ B) ≤ Module.length R (M ⧸ A) :=
  Module.length_le_of_surjective (Submodule.factor h) (Submodule.factor_surjective h)

/-- For an exact sequence `M' → M → M'' → 0` and a submodule `A ⊆ M`,
`length (M / A) = length (M' / f⁻¹(A)) + length (M'' / g(A))`. -/
theorem length_quotient_eq_add_of_exact {f : M' →ₗ[R] M} {g : M →ₗ[R] M''}
    (hg : Function.Surjective g) (hfg : Function.Exact f g) (A : Submodule R M) :
    Module.length R (M ⧸ A)
      = Module.length R (M' ⧸ A.comap f) + Module.length R (M'' ⧸ A.map g) := by
  refine Module.length_eq_add_of_exact ((A.comap f).mapQ A f le_rfl)
    (A.mapQ (A.map g) g (Submodule.le_comap_map _ _)) ?_ ?_ ?_
  · rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, Submodule.mkQ_map_self]
  · rw [← LinearMap.range_eq_top, Submodule.range_mapQ, LinearMap.range_eq_top.mpr hg,
      Submodule.map_top, Submodule.range_mkQ]
  · rw [LinearMap.exact_iff, Submodule.ker_mapQ, Submodule.comap_map_eq, hfg.linearMap_ker_eq,
      Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, Submodule.range_mapQ]

/-- For submodules `A ≤ B` of `M`, `length (M / A) = length (B / A) + length (M / B)`. -/
theorem length_quotient_eq_add_of_le {A B : Submodule R M} (h : A ≤ B) :
    Module.length R (M ⧸ A)
      = Module.length R (B ⧸ A.comap B.subtype) + Module.length R (M ⧸ B) := by
  refine Module.length_eq_add_of_exact ((A.comap B.subtype).mapQ A B.subtype le_rfl)
    (Submodule.factor h) ?_ (Submodule.factor_surjective h) ?_
  · rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, Submodule.mkQ_map_self]
  · rw [LinearMap.exact_iff, Submodule.range_mapQ, Submodule.range_subtype, Submodule.factor,
      Submodule.ker_mapQ, Submodule.comap_id]

end Module

/-- A surjective linear map between modules of equal finite length is injective. See also
[EGA, IV 2.5.7], [SGA, 3 X 3.8]. -/
theorem LinearMap.injective_of_surjective_of_length_eq (g : M →ₗ[R] M'')
    (hg : Function.Surjective g) (hlen : Module.length R M = Module.length R M'')
    (hfin : Module.length R M'' < ⊤) : Function.Injective g := by
  have h := Module.length_eq_add_of_exact g.ker.subtype g Subtype.coe_injective hg
    g.exact_subtype_ker_map
  rw [hlen] at h
  exact LinearMap.ker_eq_bot.mp <| (Submodule.subsingleton_iff_eq_bot).mp <|
    Module.length_eq_zero_iff.mp <|
      ENat.add_left_injective_of_ne_top hfin.ne_top (by simpa using h.symm)

namespace Submodule

/-- The image of `J • M` under a surjective map `M → M''` is `J • M''`. -/
theorem map_smul_top_of_surjective (J : Ideal R) {g : M →ₗ[R] M''}
    (hg : Function.Surjective g) : (J • (⊤ : Submodule R M)).map g = J • ⊤ := by
  rw [map_smul'', map_top, LinearMap.range_eq_top.mpr hg]

/-- For a submodule `N`, the submodule `J • N` pulls back to `J • ⊤` in `N`. -/
theorem comap_subtype_smul (J : Ideal R) (N : Submodule R M) :
    (J • N).comap N.subtype = J • (⊤ : Submodule R N) := by
  rw [← comap_map_eq_of_injective N.injective_subtype (J • ⊤), map_smul'', map_top,
    range_subtype]

/-- The Artin–Rees lemma for an injective map `f`: there is `c` such that
`f⁻¹(I ^ m M) = I ^ (m - c) f⁻¹(I ^ c M)` for all `m ≥ c`. -/
theorem exists_comap_pow_smul_top_eq [IsNoetherianRing R] [Module.Finite R M] (I : Ideal R)
    {f : M' →ₗ[R] M} (hf : Function.Injective f) :
    ∃ c : ℕ, ∀ m ≥ c, (I ^ m • (⊤ : Submodule R M)).comap f
      = I ^ (m - c) • (I ^ c • (⊤ : Submodule R M)).comap f := by
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul I (LinearMap.range f)
  refine ⟨c, fun m hm ↦ map_injective_of_injective hf ?_⟩
  rw [map_smul'', map_comap_eq, map_comap_eq, inf_comm, hc m hm, inf_comm]

end Submodule

end Length

namespace DCAG.HilbertSamuel

section

variable {R : Type*} [CommRing R] (I : Ideal R)

/-! ### The Hilbert function and the characteristic function -/

/-- The Hilbert function of `M` with respect to `I`: `φ_{I,M}(n) = length_R (I^n M / I^{n+1} M)`,
valued in `ℕ∞`. -/
noncomputable def hilbertFn (R : Type*) [CommRing R] (I : Ideal R)
    (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) : ℕ∞ :=
  let A : Submodule R M := I ^ n • (⊤ : Submodule R M)
  let B : Submodule R M := I ^ (n + 1) • (⊤ : Submodule R M)
  Module.length R (A ⧸ (B.comap A.subtype))

/-- The characteristic function of `M` with respect to `I`: `χ_{I,M}(n) = length_R (M / I^{n+1} M)`,
valued in `ℕ∞`. -/
noncomputable def charFn (R : Type*) [CommRing R] (I : Ideal R)
    (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) : ℕ∞ :=
  Module.length R (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M)))

/-- `χ_{I,M}(n) = φ_{I,M}(n) + length (M / I ^ n M)`. -/
theorem charFn_eq_hilbertFn_add (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) :
    charFn R I M n = hilbertFn R I M n + Module.length R (M ⧸ (I ^ n • (⊤ : Submodule R M))) :=
  Module.length_quotient_eq_add_of_le
    (Submodule.smul_mono_left (Ideal.pow_le_pow_right n.le_succ))

/-- `χ_{I,M}(n + 1) = φ_{I,M}(n + 1) + χ_{I,M}(n)`. -/
theorem charFn_succ (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) :
    charFn R I M (n + 1) = hilbertFn R I M (n + 1) + charFn R I M n :=
  charFn_eq_hilbertFn_add I M (n + 1)

/-- If `I` is an ideal of definition of a Noetherian local ring and `M` is finite, then
`M / I ^ k M` has finite length. See also [EGA, 0 16.2.1], [EGA, IV 21.10.13],
[SGA, 6 X 1.1.2]. -/
theorem length_quotient_pow_smul_top_ne_top [IsNoetherianRing R] [IsLocalRing R] {I : Ideal R}
    (hI : I.radical = IsLocalRing.maximalIdeal R) (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] (k : ℕ) :
    Module.length R (M ⧸ (I ^ k • (⊤ : Submodule R M))) ≠ ⊤ := by
  rcases eq_or_ne k 0 with rfl | hk
  · have : Subsingleton (M ⧸ (I ^ 0 • (⊤ : Submodule R M))) := by
      simp [Submodule.Quotient.subsingleton_iff]
    simp [Module.length_eq_zero]
  · have : IsArtinianRing (R ⧸ I ^ k) := by
      refine IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing _
        ⟨⟨(IsLocalRing.maximalIdeal.isMaximal R).isPrime,
          (Ideal.pow_le_self hk).trans (Ideal.le_radical.trans hI.le)⟩, fun q hq _ ↦ ?_⟩
      rw [← hI, ← Ideal.radical_pow I hk]
      exact hq.1.radical_le_iff.mpr hq.2
    have : Module.Finite (R ⧸ I ^ k) (M ⧸ (I ^ k • (⊤ : Submodule R M))) :=
      Module.Finite.of_restrictScalars_finite R _ _
    have : IsArtinian R (M ⧸ (I ^ k • (⊤ : Submodule R M))) :=
      isArtinian_of_surjective_algebraMap (R := R ⧸ I ^ k) Ideal.Quotient.mk_surjective
    exact Module.length_ne_top

/-- If `I` is an ideal of definition of a Noetherian local ring and `M` is finite, then
`χ_{I,M}` has finite values. -/
theorem charFn_ne_top [IsNoetherianRing R] [IsLocalRing R] {I : Ideal R}
    (hI : I.radical = IsLocalRing.maximalIdeal R) (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] (n : ℕ) : charFn R I M n ≠ ⊤ :=
  length_quotient_pow_smul_top_ne_top hI M (n + 1)

/-- If `I` is an ideal of definition of a Noetherian local ring and `M` is finite, then
`φ_{I,M}` has finite values. -/
theorem hilbertFn_ne_top [IsNoetherianRing R] [IsLocalRing R] {I : Ideal R}
    (hI : I.radical = IsLocalRing.maximalIdeal R) (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] (n : ℕ) : hilbertFn R I M n ≠ ⊤ :=
  ne_top_of_le_ne_top (charFn_ne_top hI M n)
    ((charFn_eq_hilbertFn_add I M n).symm ▸ le_self_add)

end

/-! ### Exact sequences -/

section Exact

variable {R : Type*} [CommRing R] (I : Ideal R) {M' M M'' : Type*} [AddCommGroup M'] [Module R M']
  [AddCommGroup M] [Module R M] [AddCommGroup M''] [Module R M''] {f : M' →ₗ[R] M}
  {g : M →ₗ[R] M''}

/-- `χ_{I,M}(n) = length (M' / f⁻¹(I ^ (n + 1) M)) + χ_{I,M''}(n)` for an exact sequence
`M' → M → M'' → 0`. -/
theorem charFn_eq_length_add_charFn (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (n : ℕ) : charFn R I M n
      = Module.length R (M' ⧸ (I ^ (n + 1) • (⊤ : Submodule R M)).comap f) + charFn R I M'' n := by
  rw [charFn, Module.length_quotient_eq_add_of_exact hg hfg,
    Submodule.map_smul_top_of_surjective _ hg, charFn]

/-- `χ_{I,M}(n) ≤ χ_{I,M'}(n) + χ_{I,M''}(n)` for an exact sequence `M' → M → M'' → 0`. -/
theorem charFn_le_add (hg : Function.Surjective g) (hfg : Function.Exact f g) (n : ℕ) :
    charFn R I M n ≤ charFn R I M' n + charFn R I M'' n := by
  rw [charFn_eq_length_add_charFn I hg hfg]
  refine add_le_add (Module.length_quotient_antitone ?_) le_rfl
  rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
  exact smul_mono_right _ le_top

/-- `χ_{I,M''}(n) ≤ χ_{I,M}(n)` for an exact sequence `M' → M → M'' → 0`. -/
theorem charFn_le_of_exact (hg : Function.Surjective g) (hfg : Function.Exact f g) (n : ℕ) :
    charFn R I M'' n ≤ charFn R I M n := by
  rw [charFn_eq_length_add_charFn I hg hfg]
  exact le_add_self

/-- For an injective map `M' → M` there is `c` with `χ_{I,M'}(n - c) ≤ χ_{I,M}(n)` for all
`n ≥ c`. -/
theorem exists_charFn_sub_le [IsNoetherianRing R] [Module.Finite R M]
    (hf : Function.Injective f) :
    ∃ c : ℕ, ∀ n ≥ c, charFn R I M' (n - c) ≤ charFn R I M n := by
  obtain ⟨c, hc⟩ := Submodule.exists_comap_pow_smul_top_eq I hf
  refine ⟨c, fun n hn ↦ ?_⟩
  rw [charFn_eq_length_add_charFn I f.range.mkQ_surjective (LinearMap.exact_map_mkQ_range f)]
  refine le_trans (Module.length_quotient_antitone ?_) le_self_add
  rw [hc (n + 1) (by lia), show n + 1 - c = (n - c) + 1 by lia]
  exact smul_mono_right _ le_top

/-- If `f⁻¹(I ^ m M) = I ^ (m - c) N`, then
`length (M / I ^ m M) = length (M'' / I ^ m M'') + length (N / I ^ (m - c) N) + length (M' / N)`. -/
private theorem length_quotient_pow_smul_top_eq (hg : Function.Surjective g)
    (hfg : Function.Exact f g) {N : Submodule R M'} {m c : ℕ}
    (h : (I ^ m • (⊤ : Submodule R M)).comap f = I ^ (m - c) • N) :
    Module.length R (M ⧸ (I ^ m • (⊤ : Submodule R M)))
      = Module.length R (M'' ⧸ (I ^ m • (⊤ : Submodule R M'')))
        + Module.length R (N ⧸ (I ^ (m - c) • (⊤ : Submodule R N))) + Module.length R (M' ⧸ N) := by
  rw [Module.length_quotient_eq_add_of_exact hg hfg, h, Submodule.map_smul_top_of_surjective _ hg,
    Module.length_quotient_eq_add_of_le (B := N) Submodule.smul_le_right,
    Submodule.comap_subtype_smul]
  ac_rfl

/-- Let `I` be an ideal of definition of a Noetherian local ring and let `0 → M' → M → M'' → 0` be
an exact sequence of finite modules. There are a submodule `N ⊆ M'` of finite colength `l` and
`c ≥ 0` such that for all `n ≥ c` `χ_{I,M}(n) = χ_{I,M''}(n) + χ_{I,N}(n - c) + l` and
`φ_{I,M}(n) = φ_{I,M''}(n) + φ_{I,N}(n - c)`. -/
@[stacks 00K6]
theorem exists_charFn_eq_and_hilbertFn_eq
    (R : Type*) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (I : Ideal R) (hI : I.radical = IsLocalRing.maximalIdeal R)
    (M' M M'' : Type*)
    [AddCommGroup M'] [Module R M']
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup M''] [Module R M'']
    (f : M' →ₗ[R] M) (g : M →ₗ[R] M'')
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) :
    ∃ (N : Submodule R M') (c : ℕ) (l : ℕ),
      Module.length R (M' ⧸ N) = (l : ℕ∞) ∧
      (∀ n ≥ c, charFn R I M n = charFn R I M'' n + charFn R I N (n - c) + (l : ℕ∞)) ∧
      (∀ n ≥ c, hilbertFn R I M n = hilbertFn R I M'' n + hilbertFn R I N (n - c)) := by
  obtain ⟨c, hc⟩ := Submodule.exists_comap_pow_smul_top_eq I hf
  set N : Submodule R M' := (I ^ c • (⊤ : Submodule R M)).comap f with hN
  have hfin : Module.length R (M' ⧸ N) ≠ ⊤ :=
    ne_top_of_le_ne_top (length_quotient_pow_smul_top_ne_top hI M c) <| by
      rw [Module.length_quotient_eq_add_of_exact hg hfg]
      exact le_self_add
  have key (m : ℕ) (hm : c ≤ m) := length_quotient_pow_smul_top_eq I hg hfg (hc m hm)
  have hchi (n : ℕ) (hn : c ≤ n) : charFn R I M n
      = charFn R I M'' n + charFn R I N (n - c) + Module.length R (M' ⧸ N) := by
    rw [charFn, key (n + 1) (by lia), show n + 1 - c = n - c + 1 by lia, charFn, charFn]
  have hl := (ENat.natCast_toNat hfin).symm
  refine ⟨N, c, _, hl, fun n hn ↦ hl ▸ hchi n hn, fun n hn ↦ ?_⟩
  refine ENat.add_left_injective_of_ne_top (length_quotient_pow_smul_top_ne_top hI M n) ?_
  beta_reduce
  rw [← charFn_eq_hilbertFn_add, hchi n hn, charFn_eq_hilbertFn_add I M'',
    charFn_eq_hilbertFn_add I N, key n hn]
  ac_rfl

end Exact

/-! ### Hilbert–Samuel polynomials -/

open Filter Polynomial

variable {R : Type*} [CommRing R] {I : Ideal R} {M' M M'' : Type*} [AddCommGroup M'] [Module R M']
  [AddCommGroup M] [Module R M] [AddCommGroup M''] [Module R M''] {P' P P'' : ℚ[X]}

/-- An ideal `I ⊆ R` is an *ideal of definition* of a local ring `(R, m)` if its
radical equals the maximal ideal `m`. See also [EGA, 0 16.2.1]. -/
@[ega "III 4.3.13", ega "IV 21.13.12.1", ega "IV 6.1.3", sga "1 I 2.1"]
def IsIdealOfDefinition [IsLocalRing R] (I : Ideal R) : Prop :=
  I.radical = IsLocalRing.maximalIdeal R

/-- The Hilbert–Samuel function `n ↦ length_R (M / I^{n+1} M)` of a finite `R`-module `M` with
respect to an ideal `I`, as a natural number. -/
noncomputable def hilbertSamuelFunction (I : Ideal R) (M : Type*) [AddCommGroup M]
    [Module R M] (n : ℕ) : ℕ :=
  (Module.length R (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M)))).toNat

/-- A polynomial `χ ∈ Q[t]` *is the Hilbert–Samuel polynomial* of `M` with respect to `I` if it
agrees with the Hilbert–Samuel function for all sufficiently large `n`. See also
[EGA, 0 16.2.1]. -/
def IsHilbertSamuelPoly (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]
    (χ : ℚ[X]) : Prop :=
  ∀ᶠ (n : ℕ) in Filter.atTop, χ.eval (n : ℚ) = (hilbertSamuelFunction I M n : ℚ)

/-- The Hilbert–Samuel function of a finite module over a Noetherian local ring is `χ_{I,M}`. -/
theorem coe_hilbertSamuelFunction [IsNoetherianRing R] [IsLocalRing R]
    (hI : I.radical = IsLocalRing.maximalIdeal R) (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] (n : ℕ) : (hilbertSamuelFunction I M n : ℕ∞) = charFn R I M n :=
  ENat.natCast_toNat (charFn_ne_top hI M n)

/-- A Hilbert–Samuel polynomial has nonnegative values at large natural numbers. -/
theorem IsHilbertSamuelPoly.eventually_eval_nonneg (h : IsHilbertSamuelPoly I M P) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ P.eval (n : ℚ) :=
  h.mono fun _ hn ↦ hn ▸ Nat.cast_nonneg _

/-- A Hilbert–Samuel polynomial has nonnegative leading coefficient. -/
theorem IsHilbertSamuelPoly.leadingCoeff_nonneg (h : IsHilbertSamuelPoly I M P) :
    0 ≤ P.leadingCoeff :=
  leadingCoeff_nonneg_of_eventually_eval_nonneg h.eventually_eval_nonneg

/-- The Hilbert–Samuel polynomial of a finite module of infinite length has positive
degree. -/
theorem IsHilbertSamuelPoly.degree_pos [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R M]
    (h : IsHilbertSamuelPoly I M P) (hI : I.radical = IsLocalRing.maximalIdeal R)
    (hM : ¬ IsFiniteLength R M) : 0 < P.degree := by
  refine not_le.mp fun hdeg ↦ ?_
  obtain ⟨n, hn⟩ := eventually_atTop.mp h
  have hchi : charFn R I M (n + 1) = charFn R I M n := by
    have h₁ := hn (n + 1) n.le_succ
    have h₂ := hn n le_rfl
    rw [eq_C_of_degree_le_zero hdeg, eval_C] at h₁ h₂
    rw [← coe_hilbertSamuelFunction hI, ← coe_hilbertSamuelFunction hI]
    exact_mod_cast h₁.symm.trans h₂
  have hphi : hilbertFn R I M (n + 1) = 0 :=
    ENat.add_left_injective_of_ne_top (charFn_ne_top hI M n) (by simp [← charFn_succ, hchi])
  rw [hilbertFn, Module.length_eq_zero_iff, Submodule.Quotient.subsingleton_iff,
    Submodule.comap_subtype_eq_top, pow_succ' I (n + 1), Submodule.mul_smul] at hphi
  have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I _ Submodule.FG.of_finite hphi
    ((Ideal.le_radical.trans hI.le).trans (IsLocalRing.maximalIdeal_le_jacobson ⊥))
  have hlen := length_quotient_pow_smul_top_ne_top hI M (n + 1)
  rw [(Submodule.quotEquivOfEqBot _ hbot).length_eq] at hlen
  exact hM (Module.length_ne_top_iff.mp hlen)

/-- The Hilbert–Samuel polynomial of a finite module of infinite length is nonzero. -/
theorem IsHilbertSamuelPoly.ne_zero [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R M]
    (h : IsHilbertSamuelPoly I M P) (hI : I.radical = IsLocalRing.maximalIdeal R)
    (hM : ¬ IsFiniteLength R M) : P ≠ 0 :=
  ne_zero_of_degree_gt (h.degree_pos hI hM)

/-- If `M' → M` is injective, some shift `Q(t) = χ_{I,M'}(t - c)` of the Hilbert–Samuel polynomial
of `M'` satisfies `Q(n) ≤ χ_{I,M}(n)` for all large `n`. -/
theorem IsHilbertSamuelPoly.exists_comp_eval_le [IsNoetherianRing R] [IsLocalRing R]
    [Module.Finite R M'] [Module.Finite R M] (hP' : IsHilbertSamuelPoly I M' P')
    (hP : IsHilbertSamuelPoly I M P) (hI : I.radical = IsLocalRing.maximalIdeal R)
    {f : M' →ₗ[R] M} (hf : Function.Injective f) :
    ∃ c : ℕ, ∀ᶠ n : ℕ in atTop, (P'.comp (X - C (c : ℚ))).eval (n : ℚ) ≤ P.eval (n : ℚ) := by
  obtain ⟨c, hc⟩ := exists_charFn_sub_le I hf
  refine ⟨c, ?_⟩
  filter_upwards [(tendsto_sub_atTop_nat c).eventually hP', hP, eventually_ge_atTop c]
    with n h' h hn
  rw [eval_comp, eval_sub, eval_X, eval_C, ← Nat.cast_sub hn, h', h]
  have := hc n hn
  rw [← coe_hilbertSamuelFunction hI, ← coe_hilbertSamuelFunction hI] at this
  exact_mod_cast this

/-- For a submodule `M' ⊆ M` of finite colength,
`χ_{I,M}(n) ≤ χ_{I,M'}(n) + length_R (M / M')` for large `n`. -/
theorem IsHilbertSamuelPoly.eventually_eval_le_add_length [IsNoetherianRing R] [IsLocalRing R]
    [Module.Finite R M] {N : Submodule R M} (hP' : IsHilbertSamuelPoly I N P')
    (hP : IsHilbertSamuelPoly I M P) (hI : I.radical = IsLocalRing.maximalIdeal R)
    (hN : IsFiniteLength R (M ⧸ N)) :
    ∀ᶠ n : ℕ in atTop,
      P.eval (n : ℚ) ≤ P'.eval (n : ℚ) + ((Module.length R (M ⧸ N)).toNat : ℚ) := by
  filter_upwards [hP', hP] with n h' h
  rw [h', h]
  have hle := (charFn_le_add I N.mkQ_surjective (LinearMap.exact_subtype_mkQ N) n).trans
    (add_le_add_right (Module.length_le_of_surjective _ (Submodule.mkQ_surjective _)) _)
  rw [← coe_hilbertSamuelFunction hI, ← coe_hilbertSamuelFunction hI,
    ← ENat.natCast_toNat (Module.length_ne_top_iff.mpr hN)] at hle
  exact_mod_cast hle

/-- Let `I` be an ideal of definition of a Noetherian local ring, let `M` be a finite module of
infinite length and let `M' ⊆ M` have finite colength. The difference of the Hilbert–Samuel
polynomials of `M` and `M'` has smaller degree than both. See also [EGA, 0 16.2.2.2]. -/
@[stacks 00KB]
theorem degree_sub_lt [IsNoetherianRing R] [IsLocalRing R]
    (I : Ideal R) (hI : IsIdealOfDefinition I)
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hM : ¬ IsFiniteLength R M)
    (M' : Submodule R M) (hM' : IsFiniteLength R (M ⧸ M'))
    (χM χM' : ℚ[X])
    (hχM : IsHilbertSamuelPoly I M χM)
    (hχM' : IsHilbertSamuelPoly I (↥M') χM') :
    (χM - χM').degree < χM.degree ∧ (χM - χM').degree < χM'.degree := by
  have hM'inf : ¬ IsFiniteLength R M' := fun h ↦ hM <| by
    rw [← Module.length_ne_top_iff] at h hM' ⊢
    rw [Module.length_eq_add_of_exact M'.subtype M'.mkQ Subtype.coe_injective M'.mkQ_surjective
      (LinearMap.exact_subtype_mkQ M')]
    exact WithTop.add_ne_top.mpr ⟨h, hM'⟩
  have hup := hχM'.eventually_eval_le_add_length hχM hI hM'
  obtain ⟨c, hc⟩ := hχM'.exists_comp_eval_le hχM hI M'.injective_subtype
  have hlow := hc.mono fun _ h ↦ h.trans_eq (add_zero _).symm
  have hQdeg := degree_comp_X_sub_C χM' c
  have hQlc := leadingCoeff_comp_X_sub_C χM' c
  have hdeg : χM.degree = χM'.degree := le_antisymm
    (degree_le_of_eventually_eval_le_add hup (hχM'.ne_zero hI hM'inf) hχM.leadingCoeff_nonneg)
    (hQdeg ▸ degree_le_of_eventually_eval_le_add hlow (hχM.ne_zero hI hM)
      (hQlc ▸ hχM'.leadingCoeff_nonneg))
  have hlc : χM.leadingCoeff = χM'.leadingCoeff := le_antisymm
    (leadingCoeff_le_of_eventually_eval_le_add hup hdeg (hχM.degree_pos hI hM))
    (hQlc ▸ leadingCoeff_le_of_eventually_eval_le_add hlow (hQdeg.trans hdeg.symm)
      (hQdeg ▸ hχM'.degree_pos hI hM'inf))
  have h := degree_sub_lt_left hdeg (hχM.ne_zero hI hM) hlc
  exact ⟨h, hdeg ▸ h⟩

end DCAG.HilbertSamuel
