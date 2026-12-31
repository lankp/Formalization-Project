/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.LocalRing.ResidueField.Instances
import Mathlib.RingTheory.MvPowerSeries.Rename
import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.PowerSeriesRing
import Preliminaries.CommutativeAlgebra.CompleteLocalRing.Noetherian.FiniteProduct
import Preliminaries.CommutativeAlgebra.CompleteLocalRing.Regular
import Preliminaries.CommutativeAlgebra.LocalRing.AdicCompleteRingEquiv
import Preliminaries.CommutativeAlgebra.Nagata.CompleteLocalRing
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs
public import SchemeTheory.ConstructionsOfSchemes.Nagata
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme

/-!
# Finite extensions of the field of Laurent series

Let `k` be an algebraically closed field.  The integral closure of $k[[t]]$ in a finite extension
of $k((t))$ is a power series ring in one variable: it is finite over $k[[t]]$, hence a complete
discrete valuation ring with residue field `k`, and Cohen's structure theorem applies.

## Main results

* `PowerSeries.nonempty_algEquiv_of_finite`: an integrally closed domain that is finite over
  $k[[t]]$ is a power series ring in one variable.
* `PowerSeries.finite_integralClosure`: the integral closure is finite.

## References

* [KKMS73] G. Kempf, F. Knudsen, D. Mumford and B. Saint-Donat, *Toroidal embeddings I*, Lecture
  Notes in Mathematics 339 (1973), Chapter I, section 1, Theorem 2, footnote.

## Tags

power series, Laurent series, Cohen structure theorem
-/

@[expose] public section

open IsLocalRing PowerSeries

universe u v

namespace PowerSeries

variable {k : Type u} [Field k]

/-- The power series ring is a complete Noetherian local ring. -/
private theorem isNoetherianCompleteLocalRing : IsNoetherianCompleteLocalRing k⟦X⟧ where
  isNoetherian := inferInstance
  isLocal := inferInstance
  isComplete := PowerSeries.isAdicComplete_maximalIdeal

/-- A domain that is finite over $k[[t]]$ is a complete Noetherian local ring. -/
private theorem isNoetherianCompleteLocalRing_of_finite (D : Type v) [CommRing D] [IsDomain D]
    [Algebra k⟦X⟧ D] [Module.Finite k⟦X⟧ D] : IsNoetherianCompleteLocalRing D := by
  obtain ⟨m, T, _, hT, ⟨e⟩⟩ :=
    exists_ringEquiv_pi_isNoetherianCompleteLocalRing
      (isNoetherianCompleteLocalRing (k := k)) (S := D)
  have h1 (i j : Fin m) : i = j := by
    classical
    by_contra hij
    have h2 (i) : e.symm (Pi.single i 1) ≠ 0 := by
      have := (hT i).isLocal
      simp
    refine mul_ne_zero (h2 i) (h2 j) ?_
    rw [← map_mul, map_eq_zero_iff _ e.symm.injective]
    ext l
    rw [Pi.mul_apply, Pi.zero_apply]
    obtain rfl | h := eq_or_ne l i
    · rw [Pi.single_eq_of_ne hij, mul_zero]
    · rw [Pi.single_eq_of_ne h, zero_mul]
  have h2 : Nonempty (Fin m) := not_isEmpty_iff.1 fun h ↦
    one_ne_zero (e.injective (Subsingleton.elim (e 1) (e 0)))
  obtain ⟨i⟩ := h2
  let : Unique (Fin m) := ⟨⟨i⟩, fun j ↦ h1 j i⟩
  let e' : T default ≃+* D := (e.trans (RingEquiv.piUnique T)).symm
  have := (hT default).isNoetherian
  have := (hT default).isLocal
  have := (hT default).isComplete
  have : IsLocalRing D := e'.isLocalRing
  exact ⟨isNoetherianRing_of_ringEquiv _ e', this, isAdicComplete_maximalIdeal_of_ringEquiv e'⟩

/-- The residue field of a local domain that contains $k[[t]]$ and is finite over it is `k`. -/
private theorem bijective_residue_comp_algebraMap [IsAlgClosed k] (D : Type v) [CommRing D]
    [IsDomain D] [IsLocalRing D] [Algebra k D] [Algebra k⟦X⟧ D] [IsScalarTower k k⟦X⟧ D]
    [Module.Finite k⟦X⟧ D] [FaithfulSMul k⟦X⟧ D] :
    Function.Bijective ((residue D).comp (algebraMap k D)) := by
  have h3 := IsAlgClosed.of_ringEquiv k (ResidueField k⟦X⟧) residueFieldOfPowerSeries.symm
  have h4 := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ResidueField k⟦X⟧)
    (K := ResidueField D)
  have h5 : (residue D).comp (algebraMap k D) =
      (algebraMap (ResidueField k⟦X⟧) (ResidueField D)).comp
        ((residue k⟦X⟧).comp (algebraMap k k⟦X⟧)) :=
    congrArg (residue D).comp (IsScalarTower.algebraMap_eq k k⟦X⟧ D)
  rw [h5, RingHom.coe_comp]
  refine h4.comp ⟨RingHom.injective _, fun y ↦ ?_⟩
  obtain ⟨f, rfl⟩ := residue_surjective y
  refine ⟨constantCoeff f, Ideal.Quotient.eq.2 ?_⟩
  rw [← ker_coeff_eq_max_ideal, RingHom.mem_ker]
  simp

/-- An integrally closed domain that contains $k[[t]]$ and is finite over it is a power series ring
in one variable, by Cohen's structure theorem [Stacks, Tag 0C0S]. -/
theorem nonempty_algEquiv_of_finite [IsAlgClosed k] (D : Type v) [CommRing D] [IsDomain D]
    [IsIntegrallyClosed D] [Algebra k D] [Algebra k⟦X⟧ D] [IsScalarTower k k⟦X⟧ D]
    [Module.Finite k⟦X⟧ D] [FaithfulSMul k⟦X⟧ D] : Nonempty (D ≃ₐ[k] k⟦X⟧) := by
  have h := isNoetherianCompleteLocalRing_of_finite (k := k) D
  have := h.isNoetherian
  have := h.isLocal
  have := h.isComplete
  have hF : ¬ IsField D := fun hD ↦ PowerSeries.not_isField
    (isField_of_isIntegral_of_isField (FaithfulSMul.algebraMap_injective k⟦X⟧ D) hD)
  have hdim : Ring.DimensionLEOne D := Ring.DimensionLEOne.of_isIntegral k⟦X⟧ D
  have hD : IsDedekindDomain D := { }
  have hV : IsDiscreteValuationRing D := ((IsDiscreteValuationRing.TFAE D hF).out 1 3).2 hD
  have h1 : Module.finrank (ResidueField D) (CotangentSpace D) = 1 :=
    ((IsDiscreteValuationRing.TFAE D hF).out 1 6).1 hV
  have h2 := IsDiscreteValuationRing.ringKrullDim_eq_one D
  have : IsRegularLocalRing D :=
    (IsRegularLocalRing.iff_finrank_cotangentSpace D).2 (by rw [h1, h2]; rfl)
  have hk := bijective_residue_comp_algebraMap (k := k) D
  obtain ⟨e⟩ :=
    (IsRegularLocalRing.nonempty_ringEquiv_and_algEquiv_mvPowerSeries.{v, 0, u} D 1 h1).2 k hk
  exact ⟨e.trans (MvPowerSeries.renameEquiv k (Equiv.equivPUnit (Fin 1)))⟩

/-- The integral closure of $k[[t]]$ in a finite extension of $k((t))$ is finite, because a complete
local ring is a Nagata ring [Stacks, Tag 032W]. -/
theorem finite_integralClosure (L : Type v) [Field L] [Algebra k⟦X⟧ L]
    [Algebra (LaurentSeries k) L] [IsScalarTower k⟦X⟧ (LaurentSeries k) L]
    [FiniteDimensional (LaurentSeries k) L] : Module.Finite k⟦X⟧ (integralClosure k⟦X⟧ L) := by
  have := (isNoetherianCompleteLocalRing (k := k)).isComplete
  have h := (IsNagataRing.of_isPrecomplete_maximalIdeal (R := k⟦X⟧)).isJapaneseRing_quotient ⊥
  exact module_finite_integralClosure_of_isJapaneseRing
    (IsJapaneseRing.of_ringEquiv (RingEquiv.quotientBot _) h) (LaurentSeries k) L

end PowerSeries
