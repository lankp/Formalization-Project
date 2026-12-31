/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/HilbertSamuel/ShortExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.HilbertFunction.Numerical
public import Preliminaries.CommutativeAlgebra.HilbertSamuel.Defs
import Preliminaries.Tags.StacksAttribute

/-!
# The Hilbert–Samuel polynomial in a short exact sequence

## Main results

* `Ideal.max_degree_eq_degree_of_exact`: let `0 → M' → M → M'' → 0` be an exact sequence of finite
  modules over a Noetherian local ring, with Hilbert–Samuel polynomials `P'`, `P`, `P''`. Then
  `max (deg P') (deg P'') = deg P`, and `deg (P - P'' - P') < deg P'` if `M'` does not have finite
  length.

## References

* [Stacks Project, Tag 00K8](https://stacks.math.columbia.edu/tag/00K8)
* [Stacks Project, Tag 00K9](https://stacks.math.columbia.edu/tag/00K9)
* [Stacks Project, Tag 00KC](https://stacks.math.columbia.edu/tag/00KC)
-/

@[expose] public section

namespace DCAG.HilbertSamuel

open Filter IsLocalRing Polynomial

/-! ### Elementary facts about rational polynomials -/

/-- The difference `p(X - c) - p(X)` of a nonzero polynomial has smaller degree than `p`. -/
private lemma degree_comp_X_sub_C_sub_lt {p : ℚ[X]} (hp : p ≠ 0) (c : ℚ) :
    (p.comp (X - C c) - p).degree < p.degree := by
  have hd := degree_comp_X_sub_C p c
  have h := Polynomial.degree_sub_lt_left hd (by rwa [Ne, ← degree_eq_bot, hd, degree_eq_bot])
    (leadingCoeff_comp_X_sub_C p c)
  rwa [hd] at h

/-- The degree of a sum of two polynomials with nonnegative leading coefficients is the maximum
of their degrees. -/
private lemma degree_add_eq_max_of_leadingCoeff_nonneg {p q : ℚ[X]} (hp : 0 ≤ p.leadingCoeff)
    (hq : 0 ≤ q.leadingCoeff) : (p + q).degree = max p.degree q.degree := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · have h := leadingCoeff_ne_zero.mpr hp0
    exact degree_add_eq_of_leadingCoeff_add_ne_zero (by positivity)

/-- If `0 ≤ p(n) ≤ q(n)` for large `n`, then `deg p ≤ deg q`. -/
private lemma degree_le_of_eventually_eval_le {p q : ℚ[X]}
    (hp : ∀ᶠ n : ℕ in atTop, 0 ≤ p.eval (n : ℚ))
    (h : ∀ᶠ n : ℕ in atTop, p.eval (n : ℚ) ≤ q.eval (n : ℚ)) : p.degree ≤ q.degree := by
  rcases eq_or_ne q 0 with rfl | hq
  · refine le_of_eq (congrArg Polynomial.degree (eq_of_eventually_eval_natCast_eq ?_))
    filter_upwards [hp, h] with n h₁ h₂ using le_antisymm h₂ (by simpa using h₁)
  · exact degree_le_of_eventually_eval_le_add (c := 0) (by simpa using h) hq
      (leadingCoeff_nonneg_of_eventually_eval_nonneg hp)

/-! ### Hilbert–Samuel polynomials over a Noetherian local ring -/

variable {R : Type*} [CommRing R] {I : Ideal R} {N : Type*} [AddCommGroup N] [Module R N]
  {P Q : ℚ[X]}

/-- A Hilbert–Samuel polynomial is unique. -/
theorem IsHilbertSamuelPoly.unique (hP : IsHilbertSamuelPoly I N P)
    (hQ : IsHilbertSamuelPoly I N Q) : P = Q :=
  eq_of_eventually_eval_natCast_eq (by filter_upwards [hP, hQ] with n h₁ h₂ using h₁.trans h₂.symm)

/-- For a finite module over a Noetherian local ring, a polynomial is the Hilbert–Samuel polynomial
if and only if its values at large `n` are the lengths of `N / I ^ (n + 1) N`. -/
theorem isHilbertSamuelPoly_iff [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R N]
    (hI : I.radical = maximalIdeal R) :
    IsHilbertSamuelPoly I N P ↔ ∀ᶠ n : ℕ in atTop, ∃ p : ℕ,
      Module.length R (N ⧸ (I ^ (n + 1) • (⊤ : Submodule R N))) = p ∧ P.eval (n : ℚ) = (p : ℚ) := by
  refine eventually_congr (.of_forall fun n ↦
    ⟨fun h ↦ ⟨_, (coe_hilbertSamuelFunction hI N n).symm, h⟩, ?_⟩)
  rintro ⟨p, hp, h⟩
  rw [h, hilbertSamuelFunction, hp, ENat.toNat_natCast]

/-- The degree of the Hilbert–Samuel function is that of the Hilbert–Samuel polynomial. -/
theorem IsHilbertSamuelPoly.hilbertSamuelDegree_eq [IsNoetherianRing R] [IsLocalRing R]
    [Module.Finite R N] (h : IsHilbertSamuelPoly I N P) (hI : I.radical = maximalIdeal R) :
    I.hilbertSamuelDegree N = P.degree := by
  have hex : ∃ Q : ℚ[X], ∀ᶠ n : ℕ in atTop, ∃ p : ℕ,
      Module.length R (N ⧸ (I ^ (n + 1) • (⊤ : Submodule R N))) = p ∧ Q.eval (n : ℚ) = (p : ℚ) :=
    ⟨P, (isHilbertSamuelPoly_iff hI).mp h⟩
  rw [Ideal.hilbertSamuelDegree, dite_eq_left hex]
  exact congrArg degree (((isHilbertSamuelPoly_iff hI).mpr hex.choose_spec).unique h)

/-- A finite module over a Noetherian local ring has a Hilbert–Samuel polynomial. See also
[EGA, 0 16.2.1]. -/
theorem exists_isHilbertSamuelPoly_binomSum [IsNoetherianRing R] [IsLocalRing R]
    (hI : I.radical = maximalIdeal R) (N : Type*) [AddCommGroup N] [Module R N]
    [Module.Finite R N] :
    ∃ (r : ℕ) (b : ℕ → ℤ),
      IsHilbertSamuelPoly I N (HilbertFunction.NumericalPoly.binomSum r b) := by
  obtain ⟨r, _, b, h⟩ := Ideal.exists_eventually_length_quotient_smul_pow_eq_sum_choose_mul I hI N
  refine ⟨r, b, (isHilbertSamuelPoly_iff hI).mpr (h.mono fun n hn ↦ ?_)⟩
  obtain ⟨-, q, hq, hqb⟩ := hn
  exact ⟨q, hq, by rw [HilbertFunction.NumericalPoly.binomSum_eval, ← hqb, Int.cast_natCast]⟩

/-! ### The Hilbert–Samuel polynomials of an exact sequence -/

section Exact

variable [IsNoetherianRing R] [IsLocalRing R] {M' M M'' : Type*}
  [AddCommGroup M'] [Module R M'] [Module.Finite R M'] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [AddCommGroup M''] [Module R M''] [Module.Finite R M'']
  {f : M' →ₗ[R] M} {g : M →ₗ[R] M''} {P' P P'' : ℚ[X]}

/-- A submodule `N ⊆ M'` and a shift `c` with
`χ_{I,M}(n) = χ_{I,M''}(n) + χ_{I,N}(n - c) + l` for all `n ≥ c` give the identity
`χ_{I,M} = χ_{I,M''} + χ_{I,N}(X - c) + l` of polynomials. -/
private lemma eq_add_comp_add_C_of_charFn_eq [Module.Finite R N] (hI : I.radical = maximalIdeal R)
    (c l : ℕ)
    (hchi : ∀ n ≥ c, charFn R I M n = charFn R I M'' n + charFn R I N (n - c) + (l : ℕ∞))
    (hP : IsHilbertSamuelPoly I M P) (hP'' : IsHilbertSamuelPoly I M'' P'')
    (hQ : IsHilbertSamuelPoly I N Q) :
    P = P'' + Q.comp (X - C (c : ℚ)) + C (l : ℚ) := by
  refine eq_of_eventually_eval_natCast_eq ?_
  filter_upwards [hP, hP'', (tendsto_sub_atTop_nat c).eventually hQ, eventually_ge_atTop c]
    with n h h'' hq hn
  rw [eval_add, eval_add, eval_C, eval_comp, eval_sub, eval_X, eval_C, ← Nat.cast_sub hn, h,
    h'', hq]
  have := hchi n hn
  simp only [← coe_hilbertSamuelFunction hI] at this
  exact_mod_cast this

/-- In a short exact sequence the degree of `χ_{I,M}` is the maximum of those of `χ_{I,M'}` and
`χ_{I,M''}`. -/
private lemma max_degree_eq (hI : I.radical = maximalIdeal R) (hfg : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hP' : IsHilbertSamuelPoly I M' P')
    (hP : IsHilbertSamuelPoly I M P) (hP'' : IsHilbertSamuelPoly I M'' P'') :
    max P'.degree P''.degree = P.degree := by
  refine le_antisymm (max_le ?_ ?_) ?_
  · obtain ⟨c, hc⟩ := hP'.exists_comp_eval_le hP hI hf
    rw [← degree_comp_X_sub_C P' (c : ℚ)]
    refine degree_le_of_eventually_eval_le ?_ hc
    filter_upwards [(tendsto_sub_atTop_nat c).eventually hP', eventually_ge_atTop c] with n h hn
    rw [eval_comp, eval_sub, eval_X, eval_C, ← Nat.cast_sub hn, h]
    exact Nat.cast_nonneg _
  · refine degree_le_of_eventually_eval_le hP''.eventually_eval_nonneg ?_
    filter_upwards [hP, hP''] with n h h''
    have := charFn_le_of_exact I hg hfg n
    rw [← coe_hilbertSamuelFunction hI, ← coe_hilbertSamuelFunction hI] at this
    rw [h, h'']
    exact_mod_cast this
  · rw [← degree_add_eq_max_of_leadingCoeff_nonneg hP'.leadingCoeff_nonneg hP''.leadingCoeff_nonneg]
    refine degree_le_of_eventually_eval_le hP.eventually_eval_nonneg ?_
    filter_upwards [hP, hP', hP''] with n h h' h''
    have := charFn_le_add I hg hfg n
    simp only [← coe_hilbertSamuelFunction hI] at this
    rw [eval_add, h, h', h'']
    exact_mod_cast this

/-- If `M'` has infinite length, then `χ_{I,M} - χ_{I,M''} - χ_{I,M'}` has smaller degree than
`χ_{I,M'}`. -/
private lemma degree_sub_sub_lt (hI : I.radical = maximalIdeal R) (hfg : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hM' : ¬ IsFiniteLength R M')
    (hP' : IsHilbertSamuelPoly I M' P') (hP : IsHilbertSamuelPoly I M P)
    (hP'' : IsHilbertSamuelPoly I M'' P'') : (P - P'' - P').degree < P'.degree := by
  obtain ⟨N, c, l, hl, hchi, -⟩ :=
    exists_charFn_eq_and_hilbertFn_eq R I hI M' M M'' f g hf hg hfg
  obtain ⟨r, b, hQ⟩ := exists_isHilbertSamuelPoly_binomSum hI N
  set Q := HilbertFunction.NumericalPoly.binomSum r b
  have hN : IsFiniteLength R (M' ⧸ N) := Module.length_ne_top_iff.mp (hl ▸ ENat.natCast_ne_top l)
  obtain ⟨h₁, h₂⟩ := degree_sub_lt I hI M' hM' N hN P' Q hP' hQ
  have hQ0 : Q ≠ 0 := ne_zero_of_degree_gt h₂
  have hdeg : Q.degree = P'.degree := by
    refine le_antisymm (le_of_not_gt fun h ↦ h₂.ne (degree_sub_eq_right_of_degree_lt h)) ?_
    exact le_of_not_gt fun h ↦ h₁.ne (degree_sub_eq_left_of_degree_lt h)
  have hsplit : P - P'' - P' = Q.comp (X - C (c : ℚ)) - Q + (-(P' - Q) + C (l : ℚ)) := by
    rw [eq_add_comp_add_C_of_charFn_eq hI c l hchi hP hP'' hQ]
    ring
  rw [hsplit]
  refine (degree_add_le _ _).trans_lt (max_lt ?_ ((degree_add_le _ _).trans_lt (max_lt ?_ ?_)))
  · exact hdeg ▸ degree_comp_X_sub_C_sub_lt hQ0 _
  · rwa [degree_neg]
  · exact degree_C_le.trans_lt (hP'.degree_pos hI hM')

end Exact

/-- Let `I` be an ideal of definition of a Noetherian local ring and let `0 → M' → M → M'' → 0` be
an exact sequence of finite modules, with Hilbert–Samuel polynomials `P'`, `P`, `P''`.

1. If `M'` has infinite length, then `P - P'' - P'` has smaller degree than `P'`.
2. `max (deg P') (deg P'') = deg P`.
3. `max d(M') d(M'') = d(M)`. -/
@[stacks 00KC, ega "0 16.2.2.2" "(1) deg bound, (2)"]
theorem _root_.Ideal.max_degree_eq_degree_of_exact
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (I : Ideal R) (hI : I.radical = maximalIdeal R)
    {M' M M'' : Type*} [AddCommGroup M'] [Module R M'] [Module.Finite R M']
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup M''] [Module R M''] [Module.Finite R M'']
    {f : M' →ₗ[R] M} {g : M →ₗ[R] M''} (hfg : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) :
    (∀ P' P P'' : ℚ[X],
      (∀ᶠ n : ℕ in atTop, ∃ p : ℕ,
          Module.length R (M' ⧸ (I ^ (n + 1) • (⊤ : Submodule R M'))) = p ∧
            P'.eval (n : ℚ) = (p : ℚ)) →
        (∀ᶠ n : ℕ in atTop, ∃ p : ℕ,
          Module.length R (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M))) = p ∧
            P.eval (n : ℚ) = (p : ℚ)) →
        (∀ᶠ n : ℕ in atTop, ∃ p : ℕ,
          Module.length R (M'' ⧸ (I ^ (n + 1) • (⊤ : Submodule R M''))) = p ∧
            P''.eval (n : ℚ) = (p : ℚ)) →
        (¬ IsFiniteLength R M' → (P - P'' - P').degree < P'.degree) ∧
          max P'.degree P''.degree = P.degree) ∧
      max (I.hilbertSamuelDegree M') (I.hilbertSamuelDegree M'') =
        I.hilbertSamuelDegree M := by
  refine ⟨fun P' P P'' hP' hP hP'' ↦ ?_, ?_⟩
  · rw [← isHilbertSamuelPoly_iff hI] at hP' hP hP''
    exact ⟨fun hM' ↦ degree_sub_sub_lt hI hfg hf hg hM' hP' hP hP'',
      max_degree_eq hI hfg hf hg hP' hP hP''⟩
  · obtain ⟨_, _, hP'⟩ := exists_isHilbertSamuelPoly_binomSum hI M'
    obtain ⟨_, _, hP⟩ := exists_isHilbertSamuelPoly_binomSum hI M
    obtain ⟨_, _, hP''⟩ := exists_isHilbertSamuelPoly_binomSum hI M''
    rw [hP'.hilbertSamuelDegree_eq hI, hP.hilbertSamuelDegree_eq hI, hP''.hilbertSamuelDegree_eq hI]
    exact max_degree_eq hI hfg hf hg hP' hP hP''

end DCAG.HilbertSamuel
