/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.Trace.Quotient

/-!
# Traces and the prime ideals of a finite free algebra over a local ring

## Main results

* `PrimeSpectrum.exists_isIdempotentElem_of_isArtinianRing`: the idempotent of a prime ideal of an
  Artinian ring.
* `exists_trace_notMem_maximalIdeal`: a lift of such an idempotent to a finite free algebra over a
  local ring has a trace which is a unit, in residue characteristic zero.
-/

public section

open IsLocalRing

/-- In an Artinian ring every prime ideal $\mathfrak{p}$ has an idempotent `c` which lies in all
prime ideals but $\mathfrak{p}$; every element outside $\mathfrak{p}$ divides `c`. -/
theorem PrimeSpectrum.exists_isIdempotentElem_of_isArtinianRing {R : Type*} [CommRing R]
    [IsArtinianRing R] (p : PrimeSpectrum R) : ∃ c : R, IsIdempotentElem c ∧ c ∉ p.asIdeal ∧
      (∀ q ≠ p, c ∈ q.asIdeal) ∧ ∀ u ∉ p.asIdeal, ∃ y, u * y * c = c := by
  classical
  have hb := PrimeSpectrum.toPiLocalization_bijective (R := R)
  obtain ⟨c, hc⟩ := hb.2 (Pi.single p 1)
  have h (q : PrimeSpectrum R) : algebraMap R (Localization.AtPrime q.asIdeal) c =
      (Pi.single p 1 : ∀ q : PrimeSpectrum R, Localization.AtPrime q.asIdeal) q := congrFun hc q
  refine ⟨c, hb.1 (by simp [hc, ← Pi.single_mul]), fun hp ↦ ?_, fun q hq ↦ ?_, fun u hu ↦ ?_⟩
  · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p.asIdeal c).2 hp
      (by simpa using (h p).trans (Pi.single_eq_same _ _) ▸ isUnit_one)
  · by_contra hc'
    have := (IsLocalization.map_units (Localization.AtPrime q.asIdeal)
      (⟨c, hc'⟩ : q.asIdeal.primeCompl))
    simp [h q, Pi.single_eq_of_ne hq] at this
  · obtain ⟨v, hv⟩ := IsLocalization.map_units (Localization.AtPrime p.asIdeal)
      (⟨u, hu⟩ : p.asIdeal.primeCompl)
    obtain ⟨y, hy⟩ := hb.2 (Pi.single p (↑v⁻¹))
    have hy' (q : PrimeSpectrum R) : algebraMap R (Localization.AtPrime q.asIdeal) y =
      (Pi.single p ↑v⁻¹ : ∀ q : PrimeSpectrum R, Localization.AtPrime q.asIdeal) q := congrFun hy q
    suffices key : ∀ q : PrimeSpectrum R, algebraMap R (Localization.AtPrime q.asIdeal)
      (u * y * c) = algebraMap R (Localization.AtPrime q.asIdeal) c from ⟨y, hb.1 (funext key)⟩
    intro q
    rw [map_mul, map_mul, h, hy']
    rcases eq_or_ne q p with rfl | hq
    · simp [← hv]
    · simp [Pi.single_eq_of_ne hq]

/-- Over a field of characteristic zero the trace of a nonzero idempotent is not zero. -/
theorem Algebra.trace_ne_zero_of_isIdempotentElem {k R : Type*} [Field k] [CharZero k] [CommRing R]
    [Algebra k R] [Module.Finite k R] {c : R} (hc : IsIdempotentElem c) (h0 : c ≠ 0) :
    Algebra.trace k R c ≠ 0 := by
  rw [Algebra.trace_apply, ne_eq, LinearMap.IsIdempotentElem.trace_eq_zero_iff]
  · exact fun h ↦ h0 (by simpa using LinearMap.congr_fun h 1)
  · exact hc.map (Algebra.lmul k R)

/-- The trace of a nilpotent element over a reduced ring is zero. -/
theorem Algebra.trace_eq_zero_of_isNilpotent {k R : Type*} [CommRing k] [IsReduced k] [CommRing R]
    [Algebra k R] {c : R} (hc : IsNilpotent c) : Algebra.trace k R c = 0 := by
  rw [Algebra.trace_apply]
  exact (LinearMap.isNilpotent_trace_of_isNilpotent (hc.map (Algebra.lmul k R))).eq_zero

section Local

variable {A C : Type*} [CommRing A] [IsLocalRing A] [CharZero (ResidueField A)] [CommRing C]
  [Algebra A C] [Module.Finite A C] [Module.Free A C]

/-- Let `A` be a local ring with maximal ideal $\mathfrak{m}$ and residue field of characteristic
zero, `C` a finite free `A`-algebra and $\mathfrak{n}$ a prime ideal over $\mathfrak{m}$.  There is
an element `c`, the idempotent of $C/\mathfrak{m}C$ which belongs to $\mathfrak{n}$, with
$\operatorname{Tr}(c) \notin \mathfrak{m}$ and
$\operatorname{Tr}(c\mathfrak{n}) \subseteq \mathfrak{m}$. -/
theorem exists_trace_notMem_maximalIdeal (n : Ideal C) [n.IsPrime]
    (hn : (maximalIdeal A).map (algebraMap A C) ≤ n) : ∃ c ∉ n,
      (∀ u ∉ n, ∃ y, u * y * c - c ∈ (maximalIdeal A).map (algebraMap A C)) ∧
      Algebra.trace A C c ∉ maximalIdeal A ∧
      ∀ w ∈ n, ∀ x, Algebra.trace A C (c * w * x) ∈ maximalIdeal A := by
  let I := (maximalIdeal A).map (algebraMap A C)
  let : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field _
  have : CharZero (A ⧸ maximalIdeal A) := inferInstanceAs (CharZero (ResidueField A))
  have : Module.Finite (A ⧸ maximalIdeal A) (C ⧸ I) := .of_restrictScalars_finite A _ _
  have : IsArtinianRing (C ⧸ I) := .of_finite (A ⧸ maximalIdeal A) _
  have hp : (n.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by simpa using hn)
  have hmem (x : C) : Ideal.Quotient.mk I x ∈ n.map (Ideal.Quotient.mk I) ↔ x ∈ n := by
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, sup_eq_left.2 hn]
  obtain ⟨c, hc, hcn, hcq, hcu⟩ :=
    PrimeSpectrum.exists_isIdempotentElem_of_isArtinianRing ⟨_, hp⟩
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine ⟨c, fun h ↦ hcn ((hmem c).2 h), fun u hu ↦ ?_, fun h ↦ ?_, fun w hw x ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hcu (Ideal.Quotient.mk I u) fun h ↦ hu ((hmem u).1 h)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨y, Ideal.Quotient.eq.1 (by simpa using hy)⟩
  · refine Algebra.trace_ne_zero_of_isIdempotentElem (k := A ⧸ maximalIdeal A) hc
      (fun h0 ↦ hcn (h0 ▸ zero_mem _)) ?_
    rw [Algebra.trace_quotient_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact h
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← Algebra.trace_quotient_mk]
    refine Algebra.trace_eq_zero_of_isNilpotent (mem_nilradical.1 ?_)
    refine nilradical_eq_sInf (C ⧸ I) ▸ Ideal.mem_sInf.2 fun {q} hq ↦ ?_
    by_cases h : (⟨q, hq⟩ : PrimeSpectrum (C ⧸ I)) = ⟨_, hp⟩
    · obtain rfl : q = _ := congrArg PrimeSpectrum.asIdeal h
      rw [hmem]
      exact n.mul_mem_right _ (n.mul_mem_left _ hw)
    · rw [map_mul, map_mul]
      exact q.mul_mem_right _ (q.mul_mem_right _ (hcq ⟨q, hq⟩ h))

end Local
