/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Flat.OpenFlatLocus
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Polynomial.Quotient
public import Preliminaries.CommutativeAlgebra.Flat.SliceNonZeroDivisor

/-!
# Flatness of hypersurfaces in affine space

A hypersurface in affine space over a Noetherian ring is flat over the base as soon as its equation
vanishes identically on no fibre.

## Main results

* `MvPolynomial.flat_quotient_span_singleton`: `R[Y]/(h)` is flat over `R`.

## References

* [Stacks Project, Tag 00MF](https://stacks.math.columbia.edu/tag/00MF)
-/

public section

namespace MvPolynomial

variable {R σ : Type*} [CommRing R]

/-- The extension of a prime ideal to a polynomial ring is prime. -/
theorem isPrime_map_C_of_isPrime (p : Ideal R) [p.IsPrime] :
    (p.map (C : R →+* MvPolynomial σ R)).IsPrime := by
  have := (quotientEquivQuotientMvPolynomial (σ := σ) p).symm.toMulEquiv.isDomain
  exact (Ideal.Quotient.isDomain_iff_prime _).1 ‹_›

/-- **A hypersurface whose equation vanishes on no fibre is flat.**  Let `R` be a Noetherian ring
and let `h` be a polynomial over `R` in finitely many variables whose image over the residue field
of every prime of `R` is nonzero.  Then `R[Y]/(h)` is flat over `R`: on each fibre `h` is a nonzero
element of a domain, so that [Stacks, Tag 00MF], AxiomMath's
`DCAG.Flatness.mem_nonZeroDivisors_atPrime_and_flat_quotient_of_fibre`, applies at every prime. -/
theorem flat_quotient_span_singleton [Finite σ] [IsNoetherianRing R] {h : MvPolynomial σ R}
    (hh : ∀ p : Ideal R, p.IsPrime → h ∉ p.map (C : R →+* MvPolynomial σ R)) :
    Module.Flat R (MvPolynomial σ R ⧸ Ideal.span {h}) := by
  refine Module.flat_of_isLocalized_maximal (MvPolynomial σ R) _
    (fun q _ ↦ LocalizedModule.AtPrime q (MvPolynomial σ R ⧸ Ideal.span {h}))
    (fun q _ ↦ LocalizedModule.mkLinearMap _ _) fun q hq ↦ ?_
  have := hq.isPrime
  refine (DCAG.Flatness.flat_localizedModule_quotient_iff q.primeCompl h).1
    (DCAG.Flatness.mem_nonZeroDivisors_atPrime_and_flat_quotient_of_fibre q ?_).2
  let p := q.comap (algebraMap R (MvPolynomial σ R))
  have hp : p.IsPrime := Ideal.IsPrime.comap _
  let P : Ideal (MvPolynomial σ R) := p.map (C : R →+* MvPolynomial σ R)
  have hP : P.IsPrime := isPrime_map_C_of_isPrime p
  have hPq : P ≤ q := Ideal.map_le_iff_le_comap.2 le_rfl
  have hdisj : Disjoint (q.primeCompl : Set (MvPolynomial σ R)) P :=
    Set.disjoint_left.2 fun x hx h ↦ hx (hPq h)
  have hmap : Ideal.map (algebraMap R (Localization.AtPrime q)) p =
      P.map (algebraMap (MvPolynomial σ R) (Localization.AtPrime q)) := by
    rw [Ideal.map_map]; rfl
  change Ideal.Quotient.mk (Ideal.map (algebraMap R (Localization.AtPrime q)) p) _ ∈
    nonZeroDivisors (Localization.AtPrime q ⧸ Ideal.map (algebraMap R (Localization.AtPrime q)) p)
  rw [hmap]
  have hprime := IsLocalization.isPrime_of_isPrime_disjoint q.primeCompl (Localization.AtPrime q)
    P hP hdisj
  refine mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hh p hp ?_
  have h1 : h ∈ (P.map (algebraMap (MvPolynomial σ R) (Localization.AtPrime q))).under
      (MvPolynomial σ R) := Ideal.mem_comap.2 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  rwa [IsLocalization.under_map_of_isPrime_disjoint q.primeCompl (Localization.AtPrime q) hP
    hdisj] at h1

end MvPolynomial
