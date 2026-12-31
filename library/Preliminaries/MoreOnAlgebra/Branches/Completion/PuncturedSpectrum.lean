/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Branches/Completion/PuncturedSpectrum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.Properties
public import Preliminaries.MoreOnAlgebra.Localization.Idempotent
public import Preliminaries.MoreOnAlgebra.Idempotents.Lifting
public import Mathlib.FieldTheory.CardinalEmb
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Descent
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TensorProduct
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.DepthRegularityAndFibres
public import Preliminaries.CommutativeAlgebra.Nagata.IntegralClosure
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat

@[expose] public section

/-!
# Punctured spectra of the completion and of the henselization

Let `A` be a Noetherian local ring with completion `Â` and henselization `Aʰ`. The punctured
spectrum of `Â` is disconnected if and only if that of `Aʰ` is.

## References

* [The Stacks Project, Tag 0C2C](https://stacks.math.columbia.edu/tag/0C2C)
-/

universe u v w x y

open Topology
open IsLocalRing
open scoped TensorProduct

open CategoryTheory CategoryTheory.Limits

/-- A disconnection of the punctured spectrum of a Noetherian local ring is cut out by two
ideals with zero product meeting only at the closed point. -/
theorem exists_ideals_of_not_isPreconnected_puncturedSpectrum
    (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (h : ¬ _root_.IsPreconnected {p : PrimeSpectrum R | p.asIdeal ≠ maximalIdeal R}) :
    ∃ I J : Ideal R, I * J = ⊥ ∧
      (∀ p : PrimeSpectrum R, I ≤ p.asIdeal → J ≤ p.asIdeal →
        p.asIdeal = maximalIdeal R) ∧
      (∃ p : PrimeSpectrum R, p.asIdeal ≠ maximalIdeal R ∧ I ≤ p.asIdeal) ∧
      (∃ p : PrimeSpectrum R, p.asIdeal ≠ maximalIdeal R ∧ J ≤ p.asIdeal) := by
  classical
  rw [isPreconnected_closed_iff] at h
  push Not at h
  obtain ⟨U, V, hU, hV, hcover, ⟨p, hp, hpU⟩, ⟨q, hq, hqV⟩, hdisj⟩ := h
  obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal U).mp hU
  obtain ⟨J, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal V).mp hV
  have hI : I ≠ ⊤ := ne_top_of_le_ne_top p.isPrime.ne_top hpU
  have hJ : J ≠ ⊤ := ne_top_of_le_ne_top q.isPrime.ne_top hqV
  have hnil : I * J ≤ nilradical R := by
    apply (PrimeSpectrum.zeroLocus_eq_univ_iff _).mp
    rw [PrimeSpectrum.zeroLocus_mul]
    apply Set.eq_univ_of_forall
    intro r
    by_cases hr : r.asIdeal = maximalIdeal R
    · exact Or.inl (by change I ≤ r.asIdeal; rw [hr]; exact le_maximalIdeal hI)
    · exact hcover hr
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hnil
    (I * J).fg_of_isNoetherianRing
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have hpow (K : Ideal R) (r : PrimeSpectrum R) : K ^ n ≤ r.asIdeal ↔ K ≤ r.asIdeal :=
    Ideal.IsPrime.pow_le_iff hn0
  refine ⟨I ^ n, J ^ n, ?_, ?_, ⟨p, hp, (hpow I p).mpr hpU⟩, ⟨q, hq, (hpow J q).mpr hqV⟩⟩
  · exact le_antisymm (by simpa only [mul_pow, Ideal.zero_eq_bot] using hn) bot_le
  · intro r hrI hrJ
    by_contra hr
    exact (Set.not_nonempty_iff_eq_empty.mpr hdisj)
      ⟨r, hr, (hpow I r).mp hrI, (hpow J r).mp hrJ⟩

end
