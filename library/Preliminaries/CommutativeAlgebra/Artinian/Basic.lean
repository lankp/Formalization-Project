/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Artinian/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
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

import Preliminaries.Tags.StacksAttribute

/-!
# Artinian rings

## Main results

* `MaximalSpectrum.algebraMap_pi_bijective`: a commutative semiring with discrete prime spectrum is
  the product of its localizations at its maximal ideals.
* `finite_dimensional_algebra_is_artinian`: a finite-dimensional algebra over a field is Artinian.

## References

* [Stacks Project, Tag 00J6](https://stacks.math.columbia.edu/tag/00J6)
* [Stacks Project, Tag 00JA](https://stacks.math.columbia.edu/tag/00JA)
* [Stacks Project, Tag 00JB](https://stacks.math.columbia.edu/tag/00JB)
-/

@[expose] public section

namespace MaximalSpectrum

@[expose] public section

/-- **Stacks 00JA and 00JB** (the product decomposition).
A commutative semiring with discrete prime spectrum — in particular an Artinian ring — is the
product of its localizations at its (finitely many) maximal ideals: for any family `Rₘ` of
localizations of `R` at the maximal ideals of `R`, the canonical map `R → ∀ 𝔪, Rₘ 𝔪` is
bijective. -/
@[stacks 00JA "The product decomposition, for an arbitrary family of localizations. Discreteness \
  of `Spec R` is the tag's own hypothesis, by \
  `PrimeSpectrum.discreteTopology_iff_finite_isMaximal_and_sInf_le_nilradical`.",
  stacks 00JB "The final assertion, under discreteness of `Spec R` in place of Artinian-ness",
  sga "3 VIIB 0.1.1" "partial"]
public theorem algebraMap_pi_bijective (R : Type*) [CommSemiring R]
    [DiscreteTopology (PrimeSpectrum R)]
    (Rₘ : MaximalSpectrum R → Type*) [∀ m, CommSemiring (Rₘ m)] [∀ m, Algebra R (Rₘ m)]
    [∀ m, IsLocalization.AtPrime (Rₘ m) m.asIdeal] :
    Function.Bijective (algebraMap R (∀ m, Rₘ m)) :=
  bijective_algebraMap_of_linearEquiv <| ((toPiLocalizationEquiv R).trans <|
    AlgEquiv.piCongrRight fun m ↦ Localization.algEquiv m.asIdeal.primeCompl (Rₘ m)).toLinearEquiv

end

end MaximalSpectrum

-- ===== merged from Sec53/Tag00JA =====

@[expose] public section

-- ===== merged from Sec53/Tag00J6 =====

-- Stacks tag 00J6: https://stacks.math.columbia.edu/tag/00J6

/-- A finite-dimensional algebra over a field is an Artinian ring. -/
@[stacks 00J6, ega "IV 2.5.8.8" "special case"]
theorem finite_dimensional_algebra_is_artinian
    (K : Type*) [Field K] (R : Type*) [Ring R] [Algebra K R]
    [FiniteDimensional K R] : IsArtinianRing R :=
  isArtinian_of_tower K inferInstance

-- ===== merged from Sec53/Tag00J8 and Sec53/Tag00J7 =====

/-! Mathlib states both of these tags, and carries them on its own declarations, so nothing is
recorded for them here. Stacks 00J8, that the Jacobson radical of an Artinian ring is
nilpotent, is `IsArtinianRing.isNilpotent_jacobson_bot`, stated for `Ideal.jacobson ⊥`, which
is `Ring.jacobson R` by `Ideal.jacobson_bot`. Stacks 00J7, that an Artinian ring has only
finitely many maximal ideals, is `IsArtinianRing.setOfPred_isMaximal_finite`. -/

add_to_stacks 00J5 "the descending chain condition, as stabilization of monotone chains"
  monotone_stabilizes_iff_artinian
