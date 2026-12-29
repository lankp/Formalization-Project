/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Spectrum/Image.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Spectrum.Prime.Topology

@[expose] public section

/-
# Problem Description

Stacks Tag 0532 (Lemma 15.21.4).

Let `R` be a commutative ring with unit and `n ≥ 0` a natural number. Work with the
polynomial ring `R[T_1, …, T_n]`, formalized as `MvPolynomial (Fin n) R`.

Given:
* An ideal `J ⊆ R[T_1, …, T_n]`, with quotient `S = R[T_1, …, T_n] / J`.
* For each `i`, a positive integer `d_i ≥ 1` and elements `α_{ij} ∈ R`
  (`j ∈ {1, …, d_i}`) such that the one-variable polynomial
  `P_i(T_i) = ∏_{j=1}^{d_i} (T_i - α_{ij})`, regarded as an element of
  `R[T_1, …, T_n]`, belongs to `J`.
* The index set of multi-indices `K = { (k_1, …, k_n) : 1 ≤ k_i ≤ d_i }`
  (here formalized as the dependent product `(i : Fin n) → Fin (d i)`).
* For each `k ∈ K` the evaluation `R`-algebra map
  `Φ_k : R[T_1, …, T_n] → R`, `T_i ↦ α_{i k_i}`.
* The image ideals `J_k = Φ_k(J) ⊆ R`.
* For an ideal `I ⊆ R`, the vanishing locus `V(I) = { p ∈ Spec(R) : I ⊆ p }`.
* The structure map `R → S` and the induced map `Spec(S) → Spec(R)`.

# Main Statement

The image of `Spec(S) → Spec(R)` equals `V( ⋂_{k ∈ K} J_k )`. Equivalently, a prime
`p ∈ Spec(R)` lies in the image iff `⋂_{k ∈ K} J_k ⊆ p`.

The proof hint: `V(⋂ J_k) = ⋃ V(J_k)`, and the image is exactly `⋃_k V(J_k)`.
The hypothesis `P_i(T_i) ∈ J` (with `d_i ≥ 1`) is what forces the image into the union.
-/

open MvPolynomial

namespace DCAG.Spectrum.PolynomialQuotientImage

variable {R : Type*} [CommRing R] {n : ℕ} (d : Fin n → ℕ)
  (α : (i : Fin n) → Fin (d i) → R)

/-- The one-variable polynomial `P_i(T_i) = ∏_{j} (T_i - α_{ij})`, regarded as an
element of `R[T_1, …, T_n]` depending only on the variable `T_i`. -/
noncomputable def factoredPoly (i : Fin n) : MvPolynomial (Fin n) R :=
  ∏ j : Fin (d i), (X i - C (α i j))

/-- Definitional unfolding of `factoredPoly`. -/
theorem factoredPoly_def (i : Fin n) :
    factoredPoly d α i = ∏ j : Fin (d i), (X i - C (α i j)) := rfl

-- ===========================================================================
-- Sub-lemmas of the decomposition (one level below the two main theorems).
--
-- Overall strategy (Stacks: "this lemma proves itself"):
--   image(Spec S → Spec R) = ⋃_k V(J_k)   and   V(⋂_k J_k) = ⋃_k V(J_k).
-- The first equality splits into the two inclusions (Lemma B: ⊇, Lemma C: ⊆);
-- the second is the finite-intersection/zeroLocus identity
-- (`PrimeSpectrum.zeroLocus_iInf`). The
-- hypothesis `P_i(T_i) ∈ J` is used only in Lemma C.
-- ===========================================================================

/-- A ring map to a domain that kills `P_i(T_i) = ∏_j (T_i - α_{ij})` must send `T_i`
to the image of one of the roots `α_{ij}`. -/
theorem exists_eq_of_factoredPoly_eq_zero {A : Type*} [CommRing A] [IsDomain A]
    (φ : MvPolynomial (Fin n) R →+* A) (hφ : ∀ i, φ (factoredPoly d α i) = 0) (i : Fin n) :
    ∃ j : Fin (d i), φ (C (α i j)) = φ (X i) := by
  have hp : ∏ j : Fin (d i), (φ (X i) - φ (C (α i j))) = 0 := by
    have := hφ i
    rw [factoredPoly_def, map_prod] at this
    simpa only [map_sub] using this
  obtain ⟨j, -, hj⟩ := (Finset.prod_eq_zero_iff
    (s := (Finset.univ : Finset (Fin (d i))))
    (f := fun j => φ (X i) - φ (C (α i j)))).mp hp
  exact ⟨j, (eq_of_sub_eq_zero hj).symm⟩

-- Main Statement(s)

end DCAG.Spectrum.PolynomialQuotientImage

-- ===== merged from DCAG.Sec9.Tag07M3 =====

/-
# Problem Description

Stacks Tag 07M3 (lemma-separate-image-closed-from-closed).

Let `φ : R → S` be a homomorphism of commutative rings. Let `I ⊆ R` be an ideal of
`R` and let `J ⊆ S` be an ideal of `S`. Suppose that the closure (in `Spec R`) of the
image of `V(J) ⊆ Spec S` under `Spec(φ) : Spec S → Spec R` is disjoint from `V(I)`:

  closure (Spec(φ) (V(J))) ∩ V(I) = ∅.

Then there exists an element `f ∈ R` such that
1. `f` maps to `1` in `R/I` (equivalently, `f - 1 ∈ I`), and
2. `φ(f) ∈ J`.
-/

-- Background and context (as comments)
--
-- * Prime spectrum. `Spec R = PrimeSpectrum R` is the set of prime ideals of `R`,
--   equipped with the Zariski topology, whose closed sets are the zero loci
--   `V(a) = {p : a ⊆ p} = PrimeSpectrum.zeroLocus a`.
--
-- * Induced map on spectra. The ring map `φ : R → S` induces the continuous map
--   `Spec(φ) = PrimeSpectrum.comap φ : Spec S → Spec R`, sending a prime ideal
--   `q ⊆ S` to its contraction `φ⁻¹(q) = Ideal.comap φ q`.
--
-- * "f maps to 1 in R/I" means `Ideal.Quotient.mk I f = 1`, equivalently `f - 1 ∈ I`.
--
-- Notes (for orientation, not part of the statement):
-- A standard fact (Stacks 00ES / 00FK) is that
--   closure (Spec(φ) (V(J))) = V(φ⁻¹(J)).
-- With it, the hypothesis becomes `V(φ⁻¹(J)) ∩ V(I) = ∅`, equivalently
-- `V(φ⁻¹(J) + I) = ∅`, equivalently `φ⁻¹(J) + I = R`, i.e. `1 = a + b` with
-- `a ∈ φ⁻¹(J)` and `b ∈ I`; then `f = a` works.

-- Main Statement(s)
