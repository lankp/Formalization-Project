/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/DeltaInvariant/Henselization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.RingTheory.KrullDimension.Basic
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.Excellent.Basic
public import Mathlib
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.Algebra.Lie.OfAssociative
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.FieldExtension
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.LocusBaseChange
public import Preliminaries.MoreOnAlgebra.FormalFibres.RingMapProperty.QuasiFiniteFormalFibres
public import Preliminaries.MoreOnAlgebra.FormalFibres.RingMapProperty.QuotientCompletion
public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.Algebra.Algebra.Shrink
public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.Algebra.Category.Ring.Instances
public import Mathlib.Algebra.Field.Shrink
public import Mathlib.Algebra.Field.ULift
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotientCompletionMap
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.Finiteness.Small
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.RingHom.EssFiniteType
public import Mathlib.RingTheory.RingHomProperties
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.Tactic
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.PowerSeriesSurjection
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuasiFinite
public import Preliminaries.CommutativeAlgebra.GeometricallyRegular.Defs
public import Preliminaries.CommutativeAlgebra.Kaehler.SmoothRingMapsInTheNoetherianCase
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.Defs
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.Localization
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TFAE
public import Preliminaries.CommutativeAlgebra.GeometricallyReduced.TensorProduct
public import Preliminaries.CommutativeAlgebra.GeometricallyReduced.TFAE
public import Preliminaries.CommutativeAlgebra.GeometricallyRegular.FieldExtension
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic
public import Preliminaries.MoreOnAlgebra.AscentAlongRegularRingHom
public import Preliminaries.MoreOnAlgebra.RegularRingHom
public import Preliminaries.CommutativeAlgebra.Serre.Defs
public import Preliminaries.CommutativeAlgebra.Serre.FaithfullyFlatDescent
public import Preliminaries.CommutativeAlgebra.Serre.FlatAscent
public import Preliminaries.CommutativeAlgebra.Smooth.RegularRing
public import Preliminaries.CommutativeAlgebra.Depth.AlgebraMap
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Support
public import Preliminaries.MoreOnAlgebra.AdicCompletion.PermanenceOfProperties
public import Preliminaries.MoreOnAlgebra.Etale.IndEtaleFibres
public import Preliminaries.CommutativeAlgebra.FormalFibres.HenselizationShared
public import Preliminaries.MoreOnAlgebra.FormalFibres.Localization
public import Preliminaries.MoreOnAlgebra.Regularity
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Small
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Preliminaries.CommutativeAlgebra.Category.CommAlgCat.FilteredColimits
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.Unramified.Finite
public import Preliminaries.CommutativeAlgebra.Etale.FilteredColimit.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.Tactic.LinearCombination
public import Preliminaries.CommutativeAlgebra.Matrix.CommSemiring
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Preliminaries.MoreOnAlgebra.Idempotents.Lifting
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Connected.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.Finiteness.Projective
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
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
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Mathlib.RingTheory.Ideal.Maps
public import Preliminaries.MoreOnAlgebra.ZariskiPair
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Preliminaries.CommutativeAlgebra.Ideal.SmulTop
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Preliminaries.CommutativeAlgebra.Henselian.HenselizationUniversalProperty
public import Preliminaries.CommutativeAlgebra.Henselian.HenselizationMinimalPrimes
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.FlatnessAndReducedness
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NormalityAndDimension
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NoetherianCompletions
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.DepthRegularityAndFibres
public import Preliminaries.CommutativeAlgebra.Nagata.Defs
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.EssFiniteType
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.Localization
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.N1Criterion
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.NagataScheme

/-!
# Henselization and strict henselization of a local ring

A henselization and a strict henselization of a local ring inherit reducedness and the Nagata
property from it, and neither changes the Krull dimension. In particular the henselization and
the strict henselization of a reduced one-dimensional Nagata local ring are again reduced,
one-dimensional and Nagata.

## Main results

* `IsLocalRing.strictHenselization_isReduced`,
  `IsLocalRing.strictHenselization_isNagataRing` and
  `IsLocalRing.strictHenselization_ringKrullDim` treat a strict henselization.

## References

* [Stacks Project, Tag 0C3V](https://stacks.math.columbia.edu/tag/0C3V)
-/

@[expose] public section

open CategoryTheory IsLocalRing
open scoped TensorProduct

universe u v w U

namespace IsLocalRing

/-! ### Ind-étale algebras: reducedness and dimension -/

/-- Ind-étaleness transfers to the universe-lifted algebra over the universe-lifted ring. -/
private theorem ind_etale_ulift {A : Type u} {Ash : Type w} [CommRing A] [CommRing Ash]
    [Algebra A Ash] (hind : (CommAlgCat.etale.{max u w} A).ind.{max u w}
      (CommAlgCat.of A (ULift.{u} Ash))) :
    letI : Algebra (ULift.{w} A) (ULift.{u} Ash) :=
      ((ULift.ringEquiv (R := Ash)).symm.toRingHom.comp
        ((algebraMap A Ash).comp (ULift.ringEquiv (R := A)).toRingHom)).toAlgebra
    (CommAlgCat.etale.{max u w} (ULift.{w} A)).ind.{max u w}
      (CommAlgCat.of (ULift.{w} A) (ULift.{u} Ash)) :=
  DCAG.Henselization.Shared.ind_etale_restrictScalars (ULift.ringEquiv (R := A))
    (CommAlgCat.of A (ULift.{u} Ash)) hind

/-! ### Properties of a strict henselization -/

variable {A : Type u} {Ash : Type w} [CommRing A] [IsLocalRing A]
  [CommRing Ash] [IsLocalRing Ash] [Algebra A Ash]

/-- A local ring and a strict henselization of it have the same Krull
dimension. -/
@[stacks 0C3V "strict_henselization_properties", sga "5 I 3.1.3" "more general"]
public lemma strictHenselization_ringKrullDim
    (ksep : Type v) [Field ksep] [Algebra (IsLocalRing.ResidueField A) ksep]
    [IsSepClosure (IsLocalRing.ResidueField A) ksep]
    [IsLocalRing.IsHenselization A ksep Ash] : ringKrullDim Ash = ringKrullDim A := by
  have : Module.FaithfullyFlat A Ash :=
    IsLocalRing.IsHenselization.faithfullyFlat (R := A) (L := ksep) (Rh := Ash)
  let A' := ULift.{w} A
  let Ash' := ULift.{u} Ash
  let eA : A' ≃+* A := ULift.ringEquiv
  let eAsh : Ash' ≃+* Ash := ULift.ringEquiv
  have : IsLocalRing A' := eA.symm.isLocalRing
  have : IsLocalRing Ash' := eAsh.symm.isLocalRing
  let : Algebra A' Ash' :=
    (eAsh.symm.toRingHom.comp ((algebraMap A Ash).comp eA.toRingHom)).toAlgebra
  have hind := ind_etale_ulift
    (IsLocalRing.IsHenselization.ind_etale (R := A) (L := ksep) (Rh := Ash))
  refine le_antisymm ?_ (ringKrullDim_le_of_faithfullyFlat A Ash)
  rw [← ringKrullDim_eq_of_ringEquiv eAsh, ← ringKrullDim_eq_of_ringEquiv eA]
  exact ringKrullDim_le_of_ind_etale A' Ash' hind

end IsLocalRing
