/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.RingTheory.LocalRing.BettiNumberHypersurface
import FourierMukai.ForStacks.RingTheory.LocalRing.BettiNumberRegular
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.KrullDimension.Regular
import StacksFrontier.RingTheory.AdicCompletion.PermanenceOfProperties
import StacksFrontier.RingTheory.CompleteLocalRing.MinimalRegularPresentation
import StacksFrontier.RingTheory.LocalCompleteIntersection.Basic

/-!
# The Poincaré series of the residue field of a complete intersection

For a complete intersection ring $R$ of codimension $c$ and embedding dimension $d$, with residue
field $k$, the Poincaré series satisfies $P^R_k(t)\,(1 - t^2)^c = (1 + t)^d$.

## Main results

* `LocalCompleteIntersection.
  exists_ringKrullDim_add_eq_and_poincareSeries_residueField_mul_one_sub_sq_pow_eq`: the Poincaré
  series.

## Implementation notes

Complete intersection rings are AxiomMath's (Stacks 09Q3); the independence of the presentation
is Stacks 09PZ (`LocalCompleteIntersection.forall_regularPresentation_iff_exists`), and the
presentation of a complete local ring by a regular local ring of the same embedding dimension is
`IsLocalRing.exists_isRegularLocalRing_surjective_spanFinrank_maximalIdeal_eq`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Theorem 7.3.3 and Remark 8.1.1.

## Tags

complete intersection, Poincaré series
-/

universe u

open IsLocalRing PowerSeries

/-- A surjection of Noetherian local rings which preserves the minimal number of generators of
the maximal ideal has kernel in the square of the maximal ideal. -/
theorem IsLocalRing.ker_le_maximalIdeal_sq_of_spanFinrank_eq {S R : Type*} [CommRing S]
    [CommRing R] [IsLocalRing S] [IsNoetherianRing S] [IsLocalRing R] (φ : S →+* R)
    (hφ : Function.Surjective φ)
    (h : (maximalIdeal S).spanFinrank = (maximalIdeal R).spanFinrank) :
    RingHom.ker φ ≤ maximalIdeal S ^ 2 := by
  have : IsLocalHom φ := IsLocalHom.of_surjective φ hφ
  intro x hx
  by_contra hx2
  have hxm : x ∈ maximalIdeal S := by
    rw [← IsLocalRing.maximalIdeal_comap φ, Ideal.mem_comap, RingHom.mem_ker.mp hx]
    exact zero_mem _
  have := Stacks.RegularLocalRing.SpanFinrank.spanFinrank_maximalIdeal_succ_le_of_surjective
    φ hφ hxm hx2 (RingHom.mem_ker.mp hx)
  lia

namespace LocalCompleteIntersection

/-- For a complete intersection ring `R` with residue field `k`, of embedding dimension `d`,
there is `c` with $\dim R + c = d$ and $P^R_k(t)\,(1 - t^2)^c = (1 + t)^d$
([Avr98, Theorem 7.3.3 (i) ⇒ (iii) and Remark 8.1.1 (2)]). -/
theorem exists_ringKrullDim_add_eq_and_poincareSeries_residueField_mul_one_sub_sq_pow_eq
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (h : IsCompleteIntersectionRing R) :
    ∃ c : ℕ, ringKrullDim R + c = (maximalIdeal R).spanFinrank ∧
      poincareSeries R (ResidueField R) * (1 - PowerSeries.X ^ 2) ^ c =
        (1 + PowerSeries.X) ^ (maximalIdeal R).spanFinrank := by
  let : IsAdicComplete (maximalIdeal (AdicCompletion (maximalIdeal R) R))
      (AdicCompletion (maximalIdeal R) R) :=
    AdicCompletion.isAdicComplete_of_fg (maximalIdeal R).fg_of_isNoetherianRing
  obtain ⟨R₀, _, _, f, hf, -, hrs⟩ := h
  have hall := (forall_regularPresentation_iff_exists (AdicCompletion (maximalIdeal R) R)).mpr
    ⟨R₀, inferInstance, inferInstance, f, hf, hrs⟩
  obtain ⟨S, _, _, φ, hφ, hfin⟩ :=
    IsLocalRing.exists_isRegularLocalRing_surjective_spanFinrank_maximalIdeal_eq
      (AdicCompletion (maximalIdeal R) R)
  obtain ⟨rs, hreg, hker⟩ := hall S φ hφ
  have hsq := IsLocalRing.ker_le_maximalIdeal_sq_of_spanFinrank_eq φ hφ hfin
  have hd : (maximalIdeal S).spanFinrank = (maximalIdeal R).spanFinrank :=
    hfin.trans AdicCompletion.spanFinrank_maximalIdeal_eq
  refine ⟨rs.length, ?_, ?_⟩
  · rw [ringKrullDim_adicCompletion_maximalIdeal (A := R),
      ← ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hφ), ← hker,
      ringKrullDim_add_length_eq_ringKrullDim_of_isRegular rs hreg, ← hd,
      IsRegularLocalRing.spanFinrank_maximalIdeal]
  · rw [← hd, ← poincareSeries_adicCompletion R,
      poincareSeries_residueField_mul_one_sub_sq_pow φ hφ rs hreg hker.symm fun r hr ↦
        hsq (hker ▸ Ideal.subset_span hr),
      poincareSeries_residueField_of_isRegularLocalRing S _
        (IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).symm]

end LocalCompleteIntersection
