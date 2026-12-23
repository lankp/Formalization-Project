/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForMathlib.Algebra.Category.ModuleCat.AlternatingResolution
import FourierMukai.ForMathlib.Algebra.Category.ModuleCat.QuotientSpanSingleton
import FourierMukai.ForStacks.RingTheory.LocalRing.BettiNumberMinimal

/-!
# Minimal free resolutions which do not terminate

Let $R$ be a local ring and $P \to M$ a minimal resolution of an $R$-module by finite free modules,
that is, one whose differentials have image in $\mathfrak m P$.  If all terms of $P$ are nonzero,
$M$ has infinite projective dimension, since the rank of $P_n$ is the $n$-th Betti number of $M$.
This is applied to $S / (a)$ for elements $a$ and $b$ of a local ring $S$ which generate each
other's annihilators.

## Main results

* `IsLocalRing.not_hasProjectiveDimensionLT_of_range_le_smul_top`: a module with a minimal free
  resolution without zero terms has infinite projective dimension.
* `IsLocalRing.not_hasProjectiveDimensionLT_quotient_span_singleton`: the case of $S / (a)$.
* `Module.Basis.not_hasProjectiveDimensionLT_quotient_span_singleton`: the case of the elements
  `x - y` and `x + y` of a local algebra with basis `1, y` over a ring containing `x`, where
  `x² = y² = 0`.
-/

universe u

open CategoryTheory

namespace IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- **Minimal resolutions and projective dimension.**  Let `P` be a resolution of a module `M` over
a local ring `R` by nonzero finite free modules whose differentials have image in $\mathfrak m P$.
Then `M` has infinite projective dimension. -/
theorem not_hasProjectiveDimensionLT_of_range_le_smul_top {M : Type u} [AddCommGroup M] [Module R M]
    (P : ProjectiveResolution (ModuleCat.of R M))
    (hP : ∀ n, LinearMap.range (P.complex.d (n + 1) n).hom ≤
      maximalIdeal R • (⊤ : Submodule R (P.complex.X n)))
    (hfree : ∀ n, Module.Free R (P.complex.X n)) (hfin : ∀ n, Module.Finite R (P.complex.X n))
    (hne : ∀ n, Nontrivial (P.complex.X n)) (n : ℕ) :
    ¬ HasProjectiveDimensionLT (ModuleCat.of R M) n := fun h ↦ by
  have := hfree n
  have := hfin n
  have := hne n
  have h₁ := bettiNumber_eq_finrank_of_range_le_smul_top P hP n
  rw [bettiNumber_eq_zero_of_hasProjectiveDimensionLT le_rfl] at h₁
  have := (Module.Free.chooseBasis R (P.complex.X n)).index_nonempty
  rw [Module.finrank_eq_card_chooseBasisIndex] at h₁
  exact Fintype.card_ne_zero h₁.symm

/-- Let `a` and `b` be elements of a local ring `S` which are not units and generate each other's
annihilators.  Then `S / (a)` has infinite projective dimension: its resolution
`… → S → S → S → S / (a) → 0` by the multiplications by `b` and `a` in turn is minimal and does not
terminate. -/
theorem not_hasProjectiveDimensionLT_quotient_span_singleton {a b : R} (hab : a * b = 0)
    (ha : ∀ x, a * x = 0 → x ∈ Ideal.span {b}) (hb : ∀ x, b * x = 0 → x ∈ Ideal.span {a})
    (ha' : ¬ IsUnit a) (hb' : ¬ IsUnit b) (n : ℕ) :
    ¬ HasProjectiveDimensionLT (ModuleCat.of R (R ⧸ Ideal.span {a})) n :=
  not_hasProjectiveDimensionLT_of_range_le_smul_top (ModuleCat.alternatingResolution hab ha hb)
    (ModuleCat.range_alternatingResolution_d_le hab ha hb ha' hb')
    (fun _ ↦ inferInstanceAs (Module.Free R R)) (fun _ ↦ inferInstanceAs (Module.Finite R R))
    (fun _ ↦ inferInstanceAs (Nontrivial R)) n

end IsLocalRing

/-- Let `S` be a local ring which is free over a ring `R` with basis `1, y`, where `y² = 0`, and let
`x` in `R` have square zero.  Then `S / (x - y)` has infinite projective dimension: the annihilator
of `x - y` is `(x + y)`, and the annihilator of `x + y` is `(x - y)`. -/
theorem Module.Basis.not_hasProjectiveDimensionLT_quotient_span_singleton {R S : Type u}
    [CommRing R] [CommRing S] [IsLocalRing S] [Algebra R S] (b : Module.Basis (Fin 2) R S) {x : R}
    {y : S} (h₀ : b 0 = 1) (h₁ : b 1 = y) (hy : y * y = 0) (hx : x * x = 0) (n : ℕ) :
    ¬ HasProjectiveDimensionLT (ModuleCat.of S (S ⧸ Ideal.span {algebraMap R S x - y})) n := by
  have hx' : algebraMap R S x * algebraMap R S x = 0 := by rw [← map_mul, hx, map_zero]
  have hneg : ∀ z : R, algebraMap R S (-z) + y = -(algebraMap R S z - y) := fun z ↦ by
    rw [map_neg]
    ring
  have hnx : IsNilpotent (algebraMap R S x) := ⟨2, (pow_two _).trans hx'⟩
  have hny : IsNilpotent y := ⟨2, (pow_two _).trans hy⟩
  refine IsLocalRing.not_hasProjectiveDimensionLT_quotient_span_singleton
    (b := algebraMap R S x + y) (by linear_combination hx' - hy)
    (fun z hz ↦ b.mem_span_singleton_of_sub_mul_eq_zero h₀ h₁ hy hz) (fun z hz ↦ ?_)
    ((Commute.all _ _).isNilpotent_sub hnx hny).not_isUnit
    ((Commute.all _ _).isNilpotent_add hnx hny).not_isUnit n
  have h := b.mem_span_singleton_of_sub_mul_eq_zero (x := -x) h₀ h₁ hy (z := z) (by
    rw [map_neg]
    linear_combination -hz)
  rwa [hneg, Ideal.span_singleton_neg] at h
