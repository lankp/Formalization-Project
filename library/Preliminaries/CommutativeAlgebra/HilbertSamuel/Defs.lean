/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/HilbertSamuel/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Preliminaries.Tags.EgaSgaAttribute
import Mathlib.RingTheory.Finiteness.Ideal

/-!
# The degree of the Hilbert–Samuel function

## Main definitions

* `Ideal.hilbertSamuelDegree`: the degree of the numerical polynomial
  `n ↦ length_R (M / I ^ (n + 1) M)`, in `WithBot ℕ`.
* `Module.hilbertSamuelDegree`: the invariant `d(M)`: the case of the maximal ideal of a local ring.

## Tags

Hilbert–Samuel function, numerical polynomial

## References

* [Stacks Project, Tag 00KA](https://stacks.math.columbia.edu/tag/00KA)
-/

@[expose] public section

open Filter IsLocalRing Polynomial

/-- The degree, an element of `{-∞, 0, 1, 2, …} = WithBot ℕ`, of the numerical polynomial
`χ_{I,M}(n) = length_R (M / I ^ (n + 1) M)`: the degree of a polynomial `P ∈ ℚ[t]` with
`P(n) = χ_{I,M}(n)` for all `n ≫ 0`, and `-∞` if there is no such polynomial. -/
@[stacks 00KA, ega "0 16.2.3"]
noncomputable def Ideal.hilbertSamuelDegree {R : Type*} [CommRing R] (I : Ideal R)
    (M : Type*) [AddCommGroup M] [Module R M] : WithBot ℕ :=
  open Classical in
  (if h : ∃ P : ℚ[X], ∀ᶠ n : ℕ in atTop, ∃ p : ℕ,
      Module.length R (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M))) = p ∧
        P.eval (n : ℚ) = (p : ℚ) then h.choose else 0).degree

/-- The invariant `d(M) ∈ {-∞, 0, 1, 2, …} = WithBot ℕ` of a module `M` over a local ring
`(R, m)`: the degree of the numerical polynomial `χ_M(n) = length_R (M / m ^ (n + 1) M)`, that is
`Ideal.hilbertSamuelDegree` at the maximal ideal. See also [EGA, 0 16.2.3]. -/
@[stacks 00KA]
noncomputable abbrev Module.hilbertSamuelDegree (R : Type*) [CommRing R] [IsLocalRing R]
    (M : Type*) [AddCommGroup M] [Module R M] : WithBot ℕ :=
  (maximalIdeal R).hilbertSamuelDegree M

/-- An ideal `I` of a local ring `(R, m)` is an *ideal of definition* if its
radical equals the maximal ideal `m`, i.e. `√I = m`. -/
@[ega "0 16.2.1", ega "III 4.3.13", ega "IV 21.13.12.1", ega "IV 6.1.3", sga "1 I 2.1"]
def IsIdealOfDefinition' {R : Type*} [CommRing R] [IsLocalRing R] (I : Ideal R) : Prop :=
  I.radical = IsLocalRing.maximalIdeal R

/-- The function `χ_{I,M}(n) = length_R (M / I^{n+1} M)`, valued in `ℕ∞`, where `I^{n+1} M` is
the submodule `I^(n+1) • ⊤` of `M`. -/
noncomputable def hilbertSamuel_chi {R : Type*} [CommRing R]
    (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) : ℕ∞ :=
  Module.length R (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M)))

/-- Let `(R, m)` be a Noetherian local ring, let `I, I'` be two ideals of definition
of `R`, and let `M` be a finite `R`-module. Then there exists a positive integer
`a` such that
  `χ_{I,M}(n) ≤ χ_{I',M}(a·n)` for all `n ≥ 1`. -/
@[stacks 00K7]
theorem chi_change_ideal_of_definition
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (I I' : Ideal R) (hI : IsIdealOfDefinition' I) (hI' : IsIdealOfDefinition' I') :
    ∃ a : ℕ, 0 < a ∧ ∀ n : ℕ, 1 ≤ n → hilbertSamuel_chi I M n ≤ hilbertSamuel_chi I' M (a * n) := by
  have hrad : I' ≤ I.radical := Ideal.le_radical.trans (hI'.trans hI.symm).le
  obtain ⟨c, hc⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (Ideal.fg_of_isNoetherianRing I')
  obtain ⟨c', hc'pos, hc'⟩ : ∃ c', 1 ≤ c' ∧ I' ^ c' ≤ I :=
    ⟨max c 1, le_max_right c 1, le_trans (Ideal.pow_le_pow_right (le_max_left c 1)) hc⟩
  refine ⟨2 * c' - 1, ?_, ?_⟩
  · omega
  intro n hn
  have hexp : c' * (n + 1) ≤ (2 * c' - 1) * n + 1 := by
    obtain ⟨e, rfl⟩ : ∃ e, c' = e + 1 := ⟨c' - 1, by omega⟩
    rw [show 2 * (e + 1) - 1 = 2 * e + 1 by omega]
    nlinarith
  have hkey : I' ^ ((2 * c' - 1) * n + 1) ≤ I ^ (n + 1) := by
    calc I' ^ ((2 * c' - 1) * n + 1)
        ≤ I' ^ (c' * (n + 1)) := Ideal.pow_le_pow_right hexp
      _ = (I' ^ c') ^ (n + 1) := by rw [← pow_mul]
      _ ≤ I ^ (n + 1) := Ideal.pow_right_mono hc' (n + 1)
  have hsmul : I' ^ ((2 * c' - 1) * n + 1) • (⊤ : Submodule R M)
      ≤ I ^ (n + 1) • (⊤ : Submodule R M) := Submodule.smul_mono hkey le_rfl
  exact Module.length_le_of_surjective _ (Submodule.factor_surjective hsmul)

/-! ## Changing the ideal of definition -/
