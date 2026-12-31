/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/MvPowerSeries/KrullDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Preliminaries.CommutativeAlgebra.MvPowerSeries.RegularLocal
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute

/-!
# The dimension of a power series ring

## Main results

* `MvPowerSeries.ringKrullDim_fin_eq_add`: `dim R[[x_1, …, x_n]] = dim R + n` for a Noetherian local
  ring `R`.
* `MvPowerSeries.ringKrullDim_le`, `MvPowerSeries.natCast_le_ringKrullDim`: over a field it is `n`.
-/

@[expose] public section

open IsLocalRing

namespace MvPowerSeries

add_to_stacks 0306 MvPowerSeries.isNoetherianRing

/-- For a Noetherian local ring `R` one has `dim R⟦X₁, …, Xₙ⟧ = dim R + n`. -/
@[ega "0 21.9.3" "partial"]
theorem ringKrullDim_fin_eq_add (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (n : ℕ) :
    ringKrullDim (MvPowerSeries (Fin n) R) = ringKrullDim R + n := by
  classical
  refine le_antisymm ?_ (ringKrullDim_add_le_mvPowerSeries R n)
  let s : Finset (MvPowerSeries (Fin n) R) := Finset.univ.image X
  have hs : (s : Set (MvPowerSeries (Fin n) R)) ⊆ Ring.jacobson (MvPowerSeries (Fin n) R) := by
    intro x hx
    simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [SetLike.mem_coe, IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, isUnit_iff_constantCoeff]
    simp
  have hspan : Ideal.span (s : Set (MvPowerSeries (Fin n) R)) =
      RingHom.ker (constantCoeff : MvPowerSeries (Fin n) R →+* R) := by
    rw [← span_X_eq_ker_constantCoeff]
    simp [s]
  have hsurj : Function.Surjective (constantCoeff : MvPowerSeries (Fin n) R →+* R) :=
    fun a ↦ ⟨C a, by simp⟩
  have hquot : ringKrullDim (MvPowerSeries (Fin n) R ⧸
      Ideal.span (s : Set (MvPowerSeries (Fin n) R))) =
      ringKrullDim R := by
    rw [hspan]
    exact ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj)
  have hcard : s.card ≤ n := by
    simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := X))
  calc ringKrullDim (MvPowerSeries (Fin n) R)
      ≤ ringKrullDim (MvPowerSeries (Fin n) R ⧸
          Ideal.span (s : Set (MvPowerSeries (Fin n) R))) + s.card :=
        ringKrullDim_le_ringKrullDim_quotient_add_card s hs
    _ = ringKrullDim R + s.card := by rw [hquot]
    _ ≤ ringKrullDim R + n := by gcongr

/-- The Krull dimension of a power series ring in `n` variables over a field is at most `n`. -/
@[ega "0 17.1.4" "(iii)"]
theorem ringKrullDim_le (k : Type*) [Field k] (n : ℕ) :
    ringKrullDim (MvPowerSeries (Fin n) k) ≤ (n : WithBot ℕ∞) := by
  simp [ringKrullDim_fin_eq_add]

/-- The Krull dimension of a power series ring in `n` variables over a field is at least `n`. -/
@[ega "0 17.1.4" "(iii)"]
theorem natCast_le_ringKrullDim (k : Type*) [Field k] (n : ℕ) :
    (n : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries (Fin n) k) := by
  simp [ringKrullDim_fin_eq_add]

end MvPowerSeries
