/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Branches/Completion/PuncturedSpectrum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Presentable.Directed
public import Mathlib.Data.Finset.Card
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.Etale.QuasiFinite
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.QuasiFinite.Weakly
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Smooth.AdicCompletion
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Support
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Henselian
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.PowerSeriesSurjection
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotEquivMapPow
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.PrincipalLocalization
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.AdicCompletion
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.FormalGlueingModuleProperties.MonoidalStructure
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.Properties
public import Preliminaries.MoreOnAlgebra.Localization.Idempotent
public import Preliminaries.MoreOnAlgebra.Idempotents.Lifting
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion
public import Preliminaries.CommutativeAlgebra.AdicCompletion.SmulTopPow
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.Finiteness.Projective
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.RingTheory.RingHom.Etale
public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Mathlib.RingTheory.Ideal.Maps
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.AdicCompletion.OfTensorProductBijective
public import Preliminaries.CommutativeAlgebra.AdicCompletion.FiniteAlgebra
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Mathlib.FieldTheory.CardinalEmb
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.RingTheory.Adjoin.Field
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TFAE
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import Mathlib.RingTheory.Polynomial.Subring
public import Preliminaries.CommutativeAlgebra.Henselian.QuasiFinite
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Descent
public import Preliminaries.CommutativeAlgebra.Etale.FilteredColimit.Basic
public import Preliminaries.CommutativeAlgebra.Flat.NormalFibres
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.Defs
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TensorProduct
public import Preliminaries.CommutativeAlgebra.GeometricallyReduced.TensorProduct
public import Preliminaries.CommutativeAlgebra.Henselian.HenselizationUniversalProperty
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.FlatnessAndReducedness
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NormalityAndDimension
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NoetherianCompletions
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.DepthRegularityAndFibres
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.BaseChange
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.AnalyticallyUnramified.Criteria.CuttingByNonzerodivisor
public import Preliminaries.CommutativeAlgebra.AnalyticallyUnramified.Criteria.MinimalPrimes
public import Preliminaries.CommutativeAlgebra.AnalyticallyUnramified.Criteria.NagataDomain
public import Preliminaries.CommutativeAlgebra.Nagata.Defs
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
