/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Excellent/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib
public import Mathlib.RingTheory.Finiteness.Small
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
import Preliminaries.MoreOnAlgebra.Catenary.Henselization
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.Data.Finset.Card
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.QuasiFinite.Weakly
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Support
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.LocalStructure
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Henselian
import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.PowerSeriesSurjection
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotEquivMapPow
import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.PrincipalLocalization
import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.AdicCompletion
import Preliminaries.CommutativeAlgebra.Localization.Glueing.FormalGlueingModuleProperties.MonoidalStructure
import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.Properties
import Preliminaries.MoreOnAlgebra.Localization.Idempotent
import Preliminaries.MoreOnAlgebra.Idempotents.Lifting
import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion
import Preliminaries.CommutativeAlgebra.AdicCompletion.SmulTopPow
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Order.SuccPred.Nat
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Sheaves.Init
import Mathlib.RingTheory.RingHom.Etale
import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.TotallySplit
import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
import Mathlib.RingTheory.Ideal.Maps
import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
import Preliminaries.CommutativeAlgebra.AdicCompletion.OfTensorProductBijective
import Preliminaries.CommutativeAlgebra.AdicCompletion.FiniteAlgebra
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.RingHom.PurelyInseparable
import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
import Mathlib.FieldTheory.CardinalEmb
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.RingTheory.Adjoin.Field
import Mathlib.RingTheory.Spectrum.Maximal.Basic
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TFAE
import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.LocalRing.ResidueField.Instances
import Mathlib.RingTheory.Polynomial.Subring
import Preliminaries.CommutativeAlgebra.Henselian.QuasiFinite
import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
import Preliminaries.CommutativeAlgebra.Smooth.Normal
import Preliminaries.MoreOnAlgebra.WeaklyEtale.Descent
import Preliminaries.CommutativeAlgebra.Etale.FilteredColimit.Basic
import Preliminaries.CommutativeAlgebra.Flat.NormalFibres
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.Defs
import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TensorProduct
public import Preliminaries.CommutativeAlgebra.GeometricallyReduced.TensorProduct
import Preliminaries.CommutativeAlgebra.Henselian.HenselizationUniversalProperty
import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.FlatnessAndReducedness
import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NormalityAndDimension
import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NoetherianCompletions
import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.DepthRegularityAndFibres
import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.BaseChange
import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.AnalyticallyUnramified.Criteria.CuttingByNonzerodivisor
public import Preliminaries.CommutativeAlgebra.AnalyticallyUnramified.Criteria.MinimalPrimes
public import Preliminaries.CommutativeAlgebra.AnalyticallyUnramified.Criteria.NagataDomain
public import Preliminaries.CommutativeAlgebra.Nagata.Defs
import Preliminaries.CommutativeAlgebra.Nagata.IntegralClosure
import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
import Preliminaries.MoreOnAlgebra.Branches.Completion.BranchCounts
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.SimpleRing.Principal
import Preliminaries.MoreOnAlgebra.Catenary.Formal
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Catenary
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Localization
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.CoefficientRing
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.PowerSeriesRing
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.RegularSubring
public import Preliminaries.MoreOnAlgebra.Derivation.Regularity
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Preliminaries.MoreOnAlgebra.AdicCompletion.PermanenceOfProperties
public import Preliminaries.MoreOnAlgebra.FormalFibres.Localization
public import Preliminaries.MoreOnAlgebra.FormalFibres.RingMapProperty.QuasiFiniteFormalFibres
public import Preliminaries.MoreOnAlgebra.FormalFibres.RingMapProperty.QuotientCompletion
public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.Algebra.Algebra.Shrink
public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.Algebra.Category.Ring.Instances
public import Mathlib.Algebra.Field.Shrink
public import Mathlib.Algebra.Field.ULift
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotientCompletionMap
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.RingHom.EssFiniteType
public import Mathlib.RingTheory.RingHomProperties
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.Tactic
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuasiFinite
public import Preliminaries.CommutativeAlgebra.GeometricallyRegular.Defs
public import Preliminaries.CommutativeAlgebra.Kaehler.SmoothRingMapsInTheNoetherianCase
public import Preliminaries.MoreOnAlgebra.GRing.Criteria
public import Preliminaries.MoreOnAlgebra.GRing.EssFiniteType
public import Preliminaries.CommutativeAlgebra.RegularRing.Defs
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.RingTheory.Unramified.Field
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.FieldExtension
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.LocusBaseChange
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.Localization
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
public import Preliminaries.MoreOnAlgebra.GRing.Defs
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Stability
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.EssFiniteType
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.Localization
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.N1Criterion
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.NagataScheme
public import Preliminaries.CommutativeAlgebra.Nagata.N1
public import Preliminaries.MoreOnAlgebra.SingularLocus
import Preliminaries.Tags.EgaSgaAttribute

@[expose] public section

/-!
# Quasi-excellent and excellent rings

Stacks Project, Chapter 15 "More on Algebra". The tags treated here are

07QT, 07QU, 07QV, 07QW, 0BJ0.

## Tag 07QT — Excellent rings

A commutative ring is quasi-excellent if it is Noetherian, a G-ring, and J-2. It is excellent
if it is quasi-excellent and universally catenary.

### Main definitions

* `IsQuasiExcellent`: the predicate that a commutative ring is quasi-excellent.
* `IsExcellent`: the predicate that a commutative ring is excellent.

### Main results

There are no results beyond the definitions.

### Implementation notes

The constituent properties are represented by their corresponding predicates for G-rings, J-2
rings, and universally catenary rings.

### References

* [Stacks Project, Tag 07QT](https://stacks.math.columbia.edu/tag/07QT)

## Tag 07QU — Essentially finite-type algebras over excellent rings

An algebra essentially of finite type over a quasi-excellent ring is quasi-excellent, and an
algebra essentially of finite type over an excellent ring is excellent.

### Main definitions

There are no new definitions.

### Main results

* `isQuasiExcellent_and_isExcellent_of_essFiniteType`: quasi-excellence and excellence
  ascend along essentially finite-type algebras.

### Implementation notes

A localization of a finite-type algebra is represented abstractly by
`Algebra.EssFiniteType R S`. The two variants in the source are combined into one conjunction.

### References

* [Stacks Project, Tag 07QU](https://stacks.math.columbia.edu/tag/07QU)

## Tag 07QV — Quasi-excellent rings are Nagata

Every quasi-excellent commutative ring is a Nagata ring.

### Main definitions

There are no new definitions.

### Main results

* `isNagataRing_of_isQuasiExcellent`: a quasi-excellent ring is Nagata.

### Implementation notes

Quasi-excellence is expressed by `IsQuasiExcellent`, and the Nagata property by
`IsNagataRing`.

### References

* [Stacks Project, Tag 07QV](https://stacks.math.columbia.edu/tag/07QV)

## Tag 07QW — Standard classes of excellent rings

Fields, Noetherian complete local rings, the integers, and Dedekind domains whose fraction
fields have characteristic zero are excellent. Excellence is preserved by finite-type ring
extensions.

### Main definitions

There are no new definitions.

### Main results

* `isExcellent_of_standard_classes_and_finiteType` gives the standard classes of
  excellent rings and stability under finite-type extensions.

### Implementation notes

Completeness of a Noetherian local ring is expressed by precompleteness for its maximal ideal,
as in Tags 07PJ and 07PX. The finite-type assertion is stated for every excellent base ring,
which simultaneously gives all the finite-type extensions listed in the source.

### References

* [Stacks Project, Tag 07QW](https://stacks.math.columbia.edu/tag/07QW)

## Tag 0BJ0 — Nagata local rings and geometrically reduced formal fibres

A Noetherian local ring is Nagata exactly when all of its formal fibres are geometrically
reduced over their residue fields.

### Main definitions

There are no new definitions.

### Implementation notes

The formal fibre at a prime `q` is expressed as
`q.Fiber (AdicCompletion (maximalIdeal A) A)`, namely the base change of the completion of `A`
to the residue field at `q`. This is the tensor-factor-reversed presentation of the formal fibre
used by `FormalFibersHaveAt`.

### References

* [The Stacks Project, Tag 0BJ0](https://stacks.math.columbia.edu/tag/0BJ0)
-/

/-! ### Stacks Tag 07QT -/

section

@[expose] public section

universe u

/-- A commutative ring is quasi-excellent if it is Noetherian, a G-ring, and J-2. -/
@[stacks 07QT "(1)", ega "IV 7.8.2" "(ii), (iii)"]
public def IsQuasiExcellent (R : Type u) [CommRing R] : Prop :=
  IsNoetherianRing R ∧ IsGRing R ∧ IsJ2 R

/-- A commutative ring is excellent if it is quasi-excellent and universally catenary. -/
@[stacks 07QT "(2)", ega "IV 7.8.2"]
public def IsExcellent (R : Type u) [CommRing R] : Prop :=
  IsQuasiExcellent R ∧ Ring.IsUniversallyCatenary R

end

/-! ### Stacks Tag 07QU -/

section

section

universe u v

private lemma isJ1_of_isLocalization
    (A : Type*) [CommRing A] (M : Submonoid A)
    (B : Type*) [CommRing B] [Algebra A B] [IsLocalization M B]
    (h : IsJ1 A) : IsJ1 B := by
  have hopen := h.preimage (PrimeSpectrum.continuous_comap (algebraMap A B))
  change IsOpen {p : PrimeSpectrum B |
    IsRegularLocalRing (Localization.AtPrime p.asIdeal)}
  convert hopen using 1
  ext p
  let : IsLocalization.AtPrime (Localization.AtPrime p.asIdeal)
      (p.asIdeal.comap (algebraMap A B)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
      (T := Localization.AtPrime p.asIdeal) p.asIdeal
  let e := IsLocalization.algEquiv
    (p.asIdeal.comap (algebraMap A B)).primeCompl
    (Localization.AtPrime (p.asIdeal.comap (algebraMap A B)))
    (Localization.AtPrime p.asIdeal)
  change IsRegularLocalRing (Localization.AtPrime p.asIdeal) ↔
    IsRegularLocalRing (Localization.AtPrime (p.asIdeal.comap (algebraMap A B)))
  exact ⟨fun _ => IsRegularLocalRing.of_ringEquiv e.symm.toRingEquiv,
    fun _ => IsRegularLocalRing.of_ringEquiv e.toRingEquiv⟩

/-- A finite-type algebra `T` over an essentially finite-type `R`-algebra `S` is a localization
of a ring `T₀` that is isomorphic to a finite-type `R`-algebra in the universe of `R`. -/
private lemma exists_isLocalization_of_finiteType
    (R : Type u) (S : Type v) (T : Type v) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra.EssFiniteType R S] [Algebra S T] [Algebra.FiniteType S T] :
    ∃ (T₀ : Type v) (_ : CommRing T₀) (M : Submonoid T₀) (_ : Algebra T₀ T)
      (_ : IsLocalization M T) (T₁ : Type u) (_ : CommRing T₁) (_ : Algebra R T₁)
      (_ : Algebra.FiniteType R T₁), Nonempty (T₁ ≃+* T₀) := by
  let : Algebra R T := ((algebraMap S T).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType S T := Algebra.EssFiniteType.of_finiteType S T
  have : Algebra.EssFiniteType R T := Algebra.EssFiniteType.comp R S T
  obtain ⟨T₀, M, hT₀, hloc⟩ :=
    (Algebra.essFiniteType_iff_exists_subalgebra R T).mp inferInstance
  have : Small.{u} T₀ := Algebra.FiniteType.small (R := R) (S := T₀)
  exact ⟨T₀, inferInstance, M, inferInstance, hloc, Shrink.{u} T₀, inferInstance, inferInstance,
    Algebra.FiniteType.equiv inferInstance (Shrink.algEquiv R T₀).symm,
    ⟨(Shrink.algEquiv R T₀).toRingEquiv⟩⟩

private lemma isJ2_of_essFiniteType
    (R : Type u) (S : Type v) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.EssFiniteType R S]
    (hR : IsJ2 R) : IsJ2 S := by
  intro T _ _ _
  obtain ⟨T₀, _, M, _, _, T₁, _, _, _, ⟨e⟩⟩ := exists_isLocalization_of_finiteType R S T
  exact isJ1_of_isLocalization T₀ M T (isJ1_of_ringEquiv e (hR T₁))

@[ega "0 16.1.4",
  ega "IV 5.1.5" "special case",
  ega "IV 5.6.3"]
private lemma isCatenary_of_isLocalization
    (A : Type*) [CommRing A] (M : Submonoid A)
    (B : Type*) [CommRing B] [Algebra A B] [IsLocalization M B]
    (hA : Ring.IsCatenary A) : Ring.IsCatenary B := by
  let e : PrimeSpectrum B ↪o PrimeSpectrum A :=
    { toFun := PrimeSpectrum.comap (algebraMap A B)
      inj' := PrimeSpectrum.localization_comap_injective B M
      map_rel_iff' := by
        intro p q
        change p.asIdeal.under A ≤ q.asIdeal.under A ↔ p.asIdeal ≤ q.asIdeal
        refine ⟨fun hpq => ?_, Ideal.comap_mono (f := algebraMap A B)⟩
        rw [← IsLocalization.map_under M B p.asIdeal,
          ← IsLocalization.map_under M B q.asIdeal]
        exact Ideal.map_mono hpq }
  have he : (Set.range e).OrdConnected := by
    rw [show Set.range e =
      {p : PrimeSpectrum A | Disjoint (M : Set A) p.asIdeal} from
        PrimeSpectrum.localization_comap_range B M]
    refine ⟨?_⟩
    rintro _ _ q hq x ⟨-, hxq⟩
    change Disjoint (M : Set A) q.asIdeal at hq
    change Disjoint (M : Set A) x.asIdeal
    rw [Set.disjoint_left] at hq ⊢
    intro a ha hax
    exact hq ha (hxq hax)
  intro p q hpq
  exact DCAG.Catenary.SurjectiveImage.IsCatenaryAt.of_image e he
    (hA (e p) (e q) (e.monotone hpq))

@[ega "IV 7.8.2" "Direction"]
private lemma isUniversallyCatenary_of_essFiniteType
    (R : Type u) (S : Type v) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.EssFiniteType R S]
    (hR : Ring.IsUniversallyCatenary R) : Ring.IsUniversallyCatenary S := by
  intro T _ _ _
  obtain ⟨T₀, _, M, _, _, T₁, _, _, _, ⟨e⟩⟩ := exists_isLocalization_of_finiteType R S T
  exact isCatenary_of_isLocalization T₀ M T
    (DCAG.Catenary.isCatenary_of_ringEquiv e (hR T₁))

/-- An algebra essentially of finite type over a quasi-excellent ring is quasi-excellent, and
an algebra essentially of finite type over an excellent ring is excellent. -/
@[stacks 07QU, ega "IV 7.8.3" "more general", ega "IV 7.8.4" "more general"]
public theorem isQuasiExcellent_and_isExcellent_of_essFiniteType
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.EssFiniteType R S] :
    (IsQuasiExcellent R → IsQuasiExcellent S) ∧
      (IsExcellent R → IsExcellent S) := by
  have hq : IsQuasiExcellent R → IsQuasiExcellent S := by
    rintro ⟨_, hg, hj2⟩
    exact ⟨Algebra.EssFiniteType.isNoetherianRing R S, isGRing_of_essFiniteType hg,
      isJ2_of_essFiniteType R S hj2⟩
  exact ⟨hq, fun h => ⟨hq h.1, isUniversallyCatenary_of_essFiniteType R S h.2⟩⟩

end

end

/-! ### Stacks Tag 07QV -/

section

section

universe u

private theorem exists_isIntegrallyClosed_away_of_isJ1
    (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (hA : IsJ1 A) :
    ∃ f : A, f ≠ 0 ∧ IsIntegrallyClosed (Localization.Away f) := by
  let η : PrimeSpectrum A := ⟨⊥, Ideal.isPrime_bot⟩
  have hη : η ∈ {x : PrimeSpectrum A |
      IsRegularLocalRing (Localization.AtPrime x.asIdeal)} := by
    change IsRegularLocalRing (Localization.AtPrime (⊥ : Ideal A))
    let : Field (Localization.AtPrime (⊥ : Ideal A)) := IsField.toField <| by
      simp [IsLocalRing.isField_iff_maximalIdeal_eq,
        ← Localization.AtPrime.map_eq_maximalIdeal]
    infer_instance
  obtain ⟨V, ⟨f, rfl⟩, hηf, hfV⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hη hA
  have hf : f ≠ 0 := by simpa [η] using hηf
  refine ⟨f, hf, ?_⟩
  have : IsDomain (Localization.Away f) := IsLocalization.Away.isDomain _ hf
  have : IsRegularRing (Localization.Away f) := (isRegularRing_iff.mpr fun p hp => by
    have hfc : f ∉ p.comap (algebraMap A (Localization.Away f)) := by
      rw [Ideal.mem_comap]
      intro hf
      exact hp.ne_top (Ideal.eq_top_of_isUnit_mem p hf
        (IsLocalization.Away.algebraMap_isUnit f))
    have hreg : IsRegularLocalRing
        (Localization.AtPrime (p.comap (algebraMap A (Localization.Away f)))) :=
      hfV (show (⟨p.comap (algebraMap A (Localization.Away f)), inferInstance⟩ :
        PrimeSpectrum A) ∈ PrimeSpectrum.basicOpen f by simpa using hfc)
    exact IsRegularLocalRing.of_ringEquiv
      (IsLocalization.localizationLocalizationAtPrimeIsoLocalization
        (Submonoid.powers f) p).toRingEquiv)
  exact IsRegularRing.isIntegrallyClosed _

@[ega "IV 7.8.4" "partial, special case"]
private theorem isN1_of_isQuasiExcellent_domain
    (A : Type u) [CommRing A] [IsDomain A]
    (hA : IsQuasiExcellent A) : IsN1 A := by
  have : IsNoetherianRing A := hA.1
  refine (isN1_iff_exists_isIntegrallyClosed_away_and_forall_isN1_atPrime A).2
    ⟨exists_isIntegrallyClosed_away_of_isJ1 A (hA.2.2 A), fun m hm => ?_⟩
  let B := Localization.AtPrime m
  let C := AdicCompletion (IsLocalRing.maximalIdeal B) B
  exact (isAnalyticallyUnramified_iff_minimalPrimes_and_isN1 B).2
    (isReduced_of_isRegularRingHom (algebraMap B C) (hA.2.1.2 m))

/-- **Stacks 07QV.** A quasi-excellent commutative ring is a Nagata ring. -/
@[stacks 07QV, ega "IV 7.8.3" "more general", ega "IV 7.8.4" "(iii)"]
public theorem isNagataRing_of_isQuasiExcellent {R : Type u} [CommRing R]
    (hR : IsQuasiExcellent R) : IsNagataRing R := by
  have : IsNoetherianRing R := hR.1
  apply ((isNagataRing_tfae (R := R)).out 3 1).mp
  refine ⟨isUniversallyJapanese_of_finiteType_isN1 R ?_, inferInstance⟩
  intro S _ _ _ _
  exact isN1_of_isQuasiExcellent_domain S
    (isQuasiExcellent_and_isExcellent_of_essFiniteType.1 hR)

end

end

/-! ### Stacks Tag 07QW -/

section

section

universe u v

@[ega "IV 5.6.4" "special case"]
private theorem isUniversallyCatenary_of_isRegularRing
    (R : Type u) [CommRing R] [IsRegularRing R] : Ring.IsUniversallyCatenary R :=
  isUniversallyCatenary_of_forall_isMaximalCohenMacaulay R fun p _ =>
    (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
      (Localization.AtPrime p)).2

/-- **Stacks 07QW.** Fields, Noetherian complete local rings, the integers, and Dedekind domains
whose fraction fields have characteristic zero are excellent; moreover, every finite-type
algebra over an excellent ring is excellent. -/
@[stacks 07QW,
  ega "IV 7.8.3" "(iii), part of (ii)",
  ega "IV 7.8.6" "(i), affine case",
  ega "IV 6.12.6" "special case", sga "3 VIB 10.10" "more general"]
public theorem isExcellent_of_standard_classes_and_finiteType :
    (∀ (K : Type u) [Field K], IsExcellent K) ∧
      (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
        [IsPrecomplete (IsLocalRing.maximalIdeal R) R], IsExcellent R) ∧
      IsExcellent ℤ ∧
      (∀ (R : Type u) [CommRing R] [IsDedekindDomain R] [CharZero (FractionRing R)],
        IsExcellent R) ∧
      (∀ (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
        [Algebra.FiniteType R S], IsExcellent R → IsExcellent S) := by
  obtain ⟨hJField, hJComplete, hJInt, _, _, hJDedekind, _⟩ :=
    isJ2_of_standard_classes_and_finiteType.{u, v}
  obtain ⟨hGField, hGComplete, hGInt, hGDedekind, _⟩ :=
    isGRing_basic_examples.{u, v}
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _
    exact ⟨⟨(hGField K).1, hGField K, hJField K⟩, isUniversallyCatenary_of_isRegularRing K⟩
  · intro R _ _ _ _
    exact ⟨⟨(hGComplete R).1, hGComplete R, hJComplete R⟩,
      isUniversallyCatenary_of_isPrecomplete_maximalIdeal R⟩
  · exact ⟨⟨hGInt.1, hGInt, hJInt⟩, isUniversallyCatenary_of_isRegularRing ℤ⟩
  · intro R _ _ _
    have : CharZero R := (algebraMap R (FractionRing R)).charZero
    exact ⟨⟨(hGDedekind R).1, hGDedekind R, hJDedekind R⟩,
      isUniversallyCatenary_of_isRegularRing R⟩
  · intro R S _ _ _ _ hR
    exact (isQuasiExcellent_and_isExcellent_of_essFiniteType
      (R := R) (S := S)).2 hR

end

end

end
