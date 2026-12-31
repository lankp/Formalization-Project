/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/CohenMacaulaySlice/KrullDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.KrullDimension.Regular

/-!
# The dimension of the quotient by a maximal regular sequence

## Main results

* `DCAG.AlgebraicGeometry.ringKrullDim_eq_zero_of_surjective_of_forall_eq_zero`: a nonzero quotient
  of a Noetherian local ring `R` in which a regular sequence of length `dim R` vanishes has Krull
  dimension zero.

## References

* [Stacks Project, Lemma 37.23.4 (Tag 0570)](https://stacks.math.columbia.edu/tag/0570)
-/

@[expose] public section

universe u

namespace DCAG.AlgebraicGeometry

/-- The quotient of a Noetherian local ring `R` by a regular sequence of length `dim R` has Krull
dimension zero. -/
private theorem ringKrullDim_quotient_eq_zero_of_isRegular {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (ss : List R)
    (hreg : RingTheory.Sequence.IsRegular R ss)
    (hlen : (ss.length : WithBot ℕ∞) = ringKrullDim R) :
    ringKrullDim (R ⧸ Ideal.ofList ss) = 0 := by
  have h := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular ss hreg
  rw [← hlen] at h
  exact ENat.WithBot.add_natCast_cancel.mp (by simpa using h)

/-- A nonzero quotient of a Noetherian local ring `R` in which a regular sequence of length `dim R`
vanishes has Krull dimension zero. -/
theorem ringKrullDim_eq_zero_of_surjective_of_forall_eq_zero {R Q : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] [CommRing Q] [Nontrivial Q] (φ : R →+* Q)
    (hφ : Function.Surjective φ) (ss : List R) (hreg : RingTheory.Sequence.IsRegular R ss)
    (hlen : (ss.length : WithBot ℕ∞) = ringKrullDim R) (hkill : ∀ a ∈ ss, φ a = 0) :
    ringKrullDim Q = 0 := by
  have hker : ∀ a ∈ Ideal.ofList ss, φ a = 0 := fun a ha ↦
    Ideal.span_le (I := RingHom.ker φ) |>.2 (fun b hb ↦ hkill b hb) ha
  refine le_antisymm ?_ ringKrullDim_nonneg_of_nontrivial
  rw [← ringKrullDim_quotient_eq_zero_of_isRegular ss hreg hlen]
  exact ringKrullDim_le_of_surjective _ (Ideal.Quotient.lift_surjective_of_surjective _ hker hφ)

end DCAG.AlgebraicGeometry
