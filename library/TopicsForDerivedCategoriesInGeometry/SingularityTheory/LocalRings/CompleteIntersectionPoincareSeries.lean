/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.KrullDimension.Regular
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.MoreOnAlgebra.AdicCompletion.PermanenceOfProperties
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.MinimalRegularPresentation
public import Preliminaries.MoreOnAlgebra.FormalFibres.QuotientCompletion
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.DepthRegularityAndFibres
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.BettiNumberHypersurface
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.BettiNumberRegular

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

public section

universe u

open IsLocalRing PowerSeries

namespace LocalCompleteIntersection

/-- The completion of a complete intersection ring `R` is the quotient of a regular local ring `S`
of the embedding dimension `d` of `R` by a regular sequence of $c=d-\dim R$ elements of the square
of the maximal ideal of `S`. -/
theorem exists_isRegular_ofList_eq_ker_adicCompletion (R : Type u) [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (h : IsCompleteIntersectionRing R) :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsRegularLocalRing S)
      (φ : S →+* AdicCompletion (maximalIdeal R) R) (rs : List S), Function.Surjective φ ∧
        RingTheory.Sequence.IsRegular S rs ∧ RingHom.ker φ = Ideal.ofList rs ∧
        (∀ r ∈ rs, r ∈ maximalIdeal S ^ 2) ∧
        (maximalIdeal S).spanFinrank = (maximalIdeal R).spanFinrank ∧
        ringKrullDim R + rs.length = (maximalIdeal R).spanFinrank := by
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
  have hsq :=
    DCAG.RegularLocalRing.SpanFinrank.ker_le_maximalIdeal_sq_of_surjective_of_spanFinrank_eq
      φ hφ hfin
  have hd : (maximalIdeal S).spanFinrank = (maximalIdeal R).spanFinrank :=
    hfin.trans AdicCompletion.spanFinrank_maximalIdeal_eq
  refine ⟨S, inferInstance, inferInstance, φ, rs, hφ, hreg, hker.symm, fun r hr ↦
    hsq (hker ▸ Ideal.subset_span hr), hd, ?_⟩
  rw [ringKrullDim_adicCompletion_maximalIdeal (A := R),
    ← ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hφ), ← hker,
    ringKrullDim_add_length_eq_ringKrullDim_of_isRegular rs hreg, ← hd,
    IsRegularLocalRing.spanFinrank_maximalIdeal]

/-- For a complete intersection ring `R` with residue field `k`, of embedding dimension `d`,
there is `c` with $\dim R + c = d$ and $P^R_k(t)\,(1 - t^2)^c = (1 + t)^d$
([Avr98, Theorem 7.3.3 (i) ⇒ (iii) and Remark 8.1.1 (2)]). -/
theorem exists_ringKrullDim_add_eq_and_poincareSeries_residueField_mul_one_sub_sq_pow_eq
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (h : IsCompleteIntersectionRing R) :
    ∃ c : ℕ, ringKrullDim R + c = (maximalIdeal R).spanFinrank ∧
      poincareSeries R (ResidueField R) * (1 - PowerSeries.X ^ 2) ^ c =
        (1 + PowerSeries.X) ^ (maximalIdeal R).spanFinrank := by
  obtain ⟨S, _, _, φ, rs, hφ, hreg, hker, hrs2, hd, hc⟩ :=
    exists_isRegular_ofList_eq_ker_adicCompletion R h
  refine ⟨rs.length, hc, ?_⟩
  rw [← hd, ← poincareSeries_adicCompletion R,
    poincareSeries_residueField_mul_one_sub_sq_pow φ hφ rs hreg hker hrs2,
    poincareSeries_residueField_of_isRegularLocalRing S _
      (IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).symm]

end LocalCompleteIntersection
