/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/HilbertSamuel/Dimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

import Mathlib.Topology.Sheaves.Presheaf

public import Preliminaries.CommutativeAlgebra.HilbertSamuel.DimensionTheorem
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ReduceModChar
public import Std.Tactic.BVDecide.Normalize.Prop
public import Preliminaries.CommutativeAlgebra.KrullDimension.Module

/-!
# The induction for the Hilbert–Samuel degree and the dimension of the support

Let `M` be a finite module over a Noetherian local ring `(R, 𝔪)`. The Hilbert–Samuel degree `d(M)`,
`Module.hilbertSamuelDegree`, is the degree of the polynomial that computes `length_R (M/𝔪^{n+1}M)`
for large `n`. It equals `dim Supp(M)`.

In a short exact sequence both invariants of the middle term are the maximum of those of the ends
(`Ideal.max_degree_eq_degree_of_exact`, `Module.supportDim_of_exact`), and both are `-∞` for the
zero module. A finite module is built from modules `R ⧸ 𝔭`, `𝔭` prime, by finitely many short exact
sequences (Mathlib's `IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime`). For `R ⧸ 𝔭` the
statement is that the Hilbert–Samuel degree of a Noetherian local ring is its dimension
(`IsLocalRing.ringKrullDim_eq_tfae`).

## Main results

* `DCAG.HilbertSamuel.SupportDimension.solution`: `d(M) = dim Supp(M)`.

## Implementation notes

`Module.hilbertSamuelDegree` is the degree of a chosen polynomial; `hilbertSamuelDegree_eq_degree`
says that it is the degree of every polynomial that computes the function, two of which agree at
infinitely many integers. `exists_computingPoly` gives such a polynomial for each `M`. The ring
`R ⧸ 𝔭` is filtered by the powers of its own maximal ideal in `IsLocalRing.ringKrullDim_eq_tfae` and
by those of `𝔪` in `d(R ⧸ 𝔭)`; `length_quotient_smul_top` compares the lengths.

## References

* [Stacks Project, Tag 00L8](https://stacks.math.columbia.edu/tag/00L8)
-/

@[expose] public section

@[expose] public section

namespace DCAG.HilbertSamuel.SupportDimension

open Filter Finset IsLocalRing Polynomial
open _root_.DCAG.HilbertFunction.NumericalPoly

/-! ### The Hilbert–Samuel degree as the degree of any computing polynomial -/

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

omit [IsNoetherianRing R] in
/-- Two polynomials computing the Hilbert–Samuel function of `M` agree at all large `n`, both
values being the length of the same quotient. -/
private lemma eventually_eval_eq_of_computing {M : Type*} [AddCommGroup M] [Module R M]
    {P Q : ℚ[X]}
    (hP : ∀ᶠ n : ℕ in atTop, ∃ p : ℕ,
      Module.length R (M ⧸ (maximalIdeal R ^ (n + 1) • (⊤ : Submodule R M))) = p ∧
        P.eval (n : ℚ) = (p : ℚ))
    (hQ : ∀ᶠ n : ℕ in atTop, ∃ p : ℕ,
      Module.length R (M ⧸ (maximalIdeal R ^ (n + 1) • (⊤ : Submodule R M))) = p ∧
        Q.eval (n : ℚ) = (p : ℚ)) :
    ∀ᶠ n : ℕ in atTop, P.eval (n : ℚ) = Q.eval (n : ℚ) := by
  filter_upwards [hP, hQ] with n hn hm
  obtain ⟨p, hp₁, hp₂⟩ := hn
  obtain ⟨q, hq₁, hq₂⟩ := hm
  have : p = q := by exact_mod_cast hp₁.symm.trans hq₁
  rw [hp₂, hq₂, this]

omit [IsNoetherianRing R] in
/-- The degree `d(M)` is the degree of *any* polynomial that computes the Hilbert–Samuel function of
`M`, since two such polynomials agree at all large `n` and hence are equal. -/
private lemma hilbertSamuelDegree_eq_degree (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] (P : ℚ[X])
    (hP : ∀ᶠ n : ℕ in atTop, ∃ p : ℕ,
      Module.length R (M ⧸ (maximalIdeal R ^ (n + 1) • (⊤ : Submodule R M))) = p ∧
        P.eval (n : ℚ) = (p : ℚ)) :
    Module.hilbertSamuelDegree R M = P.degree := by
  have hex : ∃ Q : ℚ[X], ∀ᶠ n : ℕ in atTop, ∃ p : ℕ,
      Module.length R (M ⧸ (maximalIdeal R ^ (n + 1) • (⊤ : Submodule R M))) = p ∧
        Q.eval (n : ℚ) = (p : ℚ) := ⟨P, hP⟩
  rw [Module.hilbertSamuelDegree, Ideal.hilbertSamuelDegree,
    dite_eq_left_of_eq_true (eq_true hex)]
  exact congrArg Polynomial.degree
    (eq_of_eventually_eval_natCast_eq (eventually_eval_eq_of_computing hex.choose_spec hP))

/-- The Hilbert–Samuel function of a finite module over a Noetherian local ring is computed by a
rational polynomial: `Ideal.exists_eventually_length_quotient_smul_pow_eq_sum_choose_mul` for the
maximal ideal, converted from the binomial basis by `binomSum`. -/
@[ega "0 16.2.1" "special case"]
private lemma exists_computingPoly (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ P : ℚ[X], ∀ᶠ n : ℕ in atTop, ∃ p : ℕ,
      Module.length R (M ⧸ (maximalIdeal R ^ (n + 1) • (⊤ : Submodule R M))) = p ∧
        P.eval (n : ℚ) = (p : ℚ) := by
  obtain ⟨r, _, b, hab⟩ := Ideal.exists_eventually_length_quotient_smul_pow_eq_sum_choose_mul
    (maximalIdeal R) (maximalIdeal.isMaximal R).isPrime.radical M
  refine ⟨binomSum r b, hab.mono fun n hn => ?_⟩
  obtain ⟨q, hq1, hq2⟩ := hn.2
  refine ⟨q, hq1, ?_⟩
  rw [binomSum_eval]
  exact_mod_cast hq2.symm

private lemma hilbertSamuelDegree_congr {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] (e : M ≃ₗ[R] N) :
    Module.hilbertSamuelDegree R M = Module.hilbertSamuelDegree R N := by
  have : Module.Finite R N := Module.Finite.equiv e
  obtain ⟨P, hP⟩ := exists_computingPoly (R := R) M
  have hlen : ∀ k : ℕ, Module.length R (N ⧸ (maximalIdeal R ^ k • (⊤ : Submodule R N)))
      = Module.length R (M ⧸ (maximalIdeal R ^ k • (⊤ : Submodule R M))) := fun k =>
    (LinearEquiv.length_eq (Submodule.Quotient.equiv _ _ e
      (by simp [Submodule.map_smul'']))).symm
  refine (hilbertSamuelDegree_eq_degree M P hP).trans
    (hilbertSamuelDegree_eq_degree N P ?_).symm
  filter_upwards [hP] with n hn
  obtain ⟨q, hq1, hq2⟩ := hn
  exact ⟨q, (hlen (n + 1)).trans hq1, hq2⟩

/-! ### The case of `R ⧸ 𝔭` -/

/-- The Hilbert–Samuel degree of `R ⧸ 𝔭` is the Krull dimension of `R ⧸ 𝔭`, by
`IsLocalRing.ringKrullDim_eq_tfae` for the Noetherian local ring `R ⧸ 𝔭`. -/
private lemma hilbertSamuelDegree_quotient_prime (p : Ideal R) [hp : p.IsPrime] :
    (Module.hilbertSamuelDegree R (R ⧸ p)).map (Nat.cast : ℕ → ℕ∞) = ringKrullDim (R ⧸ p) := by
  have : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp.ne_top
  have : IsLocalRing (R ⧸ p) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk p) :=
    IsLocalHom.of_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  have hmax : (maximalIdeal R).map (Ideal.Quotient.mk p) = maximalIdeal (R ⧸ p) := by
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp [sup_eq_left.mpr (le_maximalIdeal hp.ne_top)]
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp
    (Ideal.height_ne_top (I := maximalIdeal (R ⧸ p)) (maximalIdeal.isMaximal (R ⧸ p)).ne_top)
  have hdim : ringKrullDim (R ⧸ p) = (d : WithBot ℕ∞) := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hd]
    norm_cast
  obtain ⟨a, ha0, ha⟩ :=
    ((IsLocalRing.ringKrullDim_eq_tfae (R := R ⧸ p) d).out 1 2).mp hdim
  have hP : ∀ᶠ n : ℕ in atTop, ∃ q : ℕ,
      Module.length R ((R ⧸ p) ⧸ (maximalIdeal R ^ (n + 1) • (⊤ : Submodule R (R ⧸ p)))) = q ∧
        (binomSum d a).eval (n : ℚ) = (q : ℚ) := by
    filter_upwards [ha] with n hn
    obtain ⟨q, hq1, hq2⟩ := hn
    refine ⟨q, ?_, ?_⟩
    · rw [length_quotient_smul_top, Ideal.map_pow, hmax]
      exact hq1
    · rw [binomSum_eval, ← hq2]
      push_cast
      ring
  rw [hilbertSamuelDegree_eq_degree (R ⧸ p) (binomSum d a) hP, binomSum_degree d a ha0, hdim,
    WithBot.map_natCast]
  norm_cast

/-! ### The induction -/

private lemma withBot_map_natCast_max (a b : WithBot ℕ) :
    WithBot.map (Nat.cast : ℕ → ℕ∞) (max a b)
      = max (WithBot.map (Nat.cast : ℕ → ℕ∞) a) (WithBot.map (Nat.cast : ℕ → ℕ∞) b) := by
  induction a using WithBot.recBotCoe with
  | bot => simp
  | coe x =>
    induction b using WithBot.recBotCoe with
    | bot => simp
    | coe y =>
      simp only [WithBot.map_coe, ← WithBot.coe_max]
      norm_cast

/-- For a finite module `M` over a Noetherian local ring `R`, the Hilbert–Samuel degree of `M`,
viewed in `WithBot ℕ∞`, is the dimension of the support of `M`. -/
public theorem solution (R : Type*) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    (Module.hilbertSamuelDegree R M).map (Nat.cast : ℕ → ℕ∞) = Module.supportDim R M := by
  induction ‹Module.Finite R M› using
    IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime with
  | subsingleton N =>
    rw [Module.supportDim_eq_bot_of_subsingleton,
      hilbertSamuelDegree_eq_degree N 0 (by
        filter_upwards with n
        exact ⟨0, Module.length_eq_zero, by simp⟩),
      degree_zero, WithBot.map_bot]
  | quotient N p e =>
    have : Module.Finite R (R ⧸ p.asIdeal) := Module.Finite.equiv e
    rw [hilbertSamuelDegree_congr e, Module.supportDim_eq_of_equiv e,
      Module.supportDim_quotient_eq_ringKrullDim]
    exact hilbertSamuelDegree_quotient_prime p.asIdeal
  | exact N₁ N₂ N₃ f g hf hg hfg ih₁ ih₃ =>
    have hmax : max (Module.hilbertSamuelDegree R N₁) (Module.hilbertSamuelDegree R N₃)
        = Module.hilbertSamuelDegree R N₂ :=
      (Ideal.max_degree_eq_degree_of_exact (maximalIdeal R)
        (maximalIdeal.isMaximal R).isPrime.radical hfg hf hg).2
    rw [← hmax, Module.supportDim_of_exact hfg hf hg, withBot_map_natCast_max, ih₁, ih₃]

end DCAG.HilbertSamuel.SupportDimension

end

/-!
# The Hilbert–Samuel degree of a finite module is the dimension of its support

Let `(R, 𝔪)` be a Noetherian local ring and `M` a finite `R`-module. The Hilbert–Samuel degree
`d(M)` is the degree of the polynomial that computes `χ_M(n) = length_R (M / 𝔪 ^ (n + 1) M)` for
large `n`, and `dim Supp(M)` is the Krull dimension of the set of primes `𝔭` with `M_𝔭 ≠ 0`. They
are equal, and `-∞` exactly for `M = 0`.

## Main results

* `Module.hilbertSamuelDegree_eq_supportDim`: `d(M) = dim Supp(M)`.

## Implementation notes

The degree is an element of `WithBot ℕ` and `Module.supportDim R M` one of `WithBot ℕ∞`. The
equation stands in `WithBot ℕ∞`, so that it also says that the dimension is finite.

The hypotheses are needed. If `R` is a polynomial ring in infinitely many variables over a field,
localized at the origin, and `M = R`, then `χ_M` is infinite, so that `d(M) = -∞`. If `R = k⟦x⟧` and
`M = k((x))`, then `𝔪 M = M`, so that `d(M) = -∞`, and `Supp(M)` has dimension `1`.

## References

* [Stacks Project, Tag 00L8](https://stacks.math.columbia.edu/tag/00L8)

## Tags

Hilbert–Samuel function, degree, dimension, support, Noetherian local ring
-/

namespace Module



/-- **Stacks 00L8**. Let `R` be a Noetherian local ring and let `M` be a finite `R`-module. Then the
Hilbert–Samuel degree `d(M)` equals the dimension of the support of `M`, that is, the Krull
dimension of `Supp(M) ⊆ Spec(R)`.

The equation is stated in `WithBot ℕ∞`, where `dim Supp(M)` lives, with `d(M) : WithBot ℕ`
transported along the order embedding `WithBot.map (Nat.cast : ℕ → ℕ∞)`; it therefore also
asserts that `dim Supp(M)` is finite. Both sides are `⊥ = -∞` exactly when `M = 0`. -/
@[stacks 00L8, ega "0 16.2.3" "special case"]
public theorem hilbertSamuelDegree_eq_supportDim (R : Type*) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    (hilbertSamuelDegree R M).map (Nat.cast : ℕ → ℕ∞) = supportDim R M :=
    by apply DCAG.HilbertSamuel.SupportDimension.solution

end Module
