/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/RelativeExistence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Basic
public import Preliminaries.MoreOnAlgebra.TorAmplitude.DerivedComparison
public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.MoreOnAlgebra.ExtendScalars.DerivedHomology
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.BaseChange
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.KInjective.ChangeOfRings
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.RelativelyPerfect
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality
public import Preliminaries.ModulesOnSites.ExtendScalarsBaseRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChange
public import Preliminaries.MoreOnAlgebra.Perfect.LargeUniverse
public import Mathlib
public import Preliminaries.CommutativeAlgebra.Nakayama
public import Preliminaries.MoreOnAlgebra.Projective.Nakayama
public import Preliminaries.MoreOnAlgebra.Perfect.Defs
public import Preliminaries.MoreOnAlgebra.Perfect.Lifting
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Characterization
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Comparison
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FlatResolution
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Composition
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Nakayama
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet
public import Mathlib.Topology.Spectral.ConstructibleTopology
public import Mathlib.Algebra.Module.StablyFree.Basic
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
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Flat.LocallyFree
public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.FiniteProjective
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.RingTheory.TensorProduct.Basic
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Tactic.Abel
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
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Mathlib.RingTheory.Ideal.Maps
public import Preliminaries.MoreOnAlgebra.Idempotents.Lifting
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Mathlib.Algebra.Polynomial.Div
public import Preliminaries.MoreOnAlgebra.ZariskiPair
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Preliminaries.CommutativeAlgebra.Module.Projective.Lifting
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsRingIso
public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic.TFAE
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Composition
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Finite
public import Preliminaries.MoreOnAlgebra.Absolute
public import Preliminaries.MoreOnAlgebra.Flat
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.Defs
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.FlatBaseChangeHomology
public import Preliminaries.MoreOnAlgebra.BridgeA.Basic
public import Preliminaries.MoreOnAlgebra.MateReduction
public import Preliminaries.MoreOnAlgebra.ComparisonMateDualizing
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.RingEquivIso
public import Preliminaries.MoreOnAlgebra.HomComplex.ProjectiveRHom
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Presentation
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomothety.DiagonalModelHom
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FibreDimensionBound
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Criterion
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FaithfullyFlat
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.RelativeDualizing
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.RelativeDualizingBaseChange
public import Preliminaries.MoreOnAlgebra.PerfectPresentation
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.FlatComplex
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Representative
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Preliminaries.MoreOnAlgebra.Dualizing.LocalCohomology.LocalDualityExt
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Defs
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom
public import Preliminaries.MoreOnAlgebra.HomComplex.RingEquivTransport
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomothety.BLinear
public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomothety.Equivariance
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Tor.IndependenceFlatModule
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FlatAlgebraBaseChange
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RelativeComposition
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.BaseChange
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroTor
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroCriterion
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.FibreCriteria
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.TorAndNilpotentDescent
public import Preliminaries.CommutativeAlgebra.Flat.ShortExact
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjective
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjectiveLocalize
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.DerivedTensor
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.FiniteTypeModel
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.DirectedModel
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.UniverseTransport
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Existence of a relative dualizing complex

Let `R → A` be a flat ring map of finite presentation.  This file proves that there is a
relative dualizing complex for `R → A` in the sense of [stacks 0E2C], which is part (1) of
[stacks 0E2F].

## The proof

The source reduces to the Noetherian case, and so does this file.  By [stacks 00R1],
`Algebra.exists_subring_finiteType_int_isPushout_isBaseChange`, there is a subring `R₀ ⊆ R` of
finite type over `ℤ` and an `R₀`-algebra `A₀` of finite type with `A = R ⊗_{R₀} A₀`.  In the
directed system of finite type `ℤ`-subalgebras of `R` containing `R₀` the algebra becomes flat at
some stage, by the localized flatness argument of [stacks 02JO],
`Algebra.FiniteTypeSystem.exists_flat_stage`: flatness of `A` over `R` gives flatness of each
localization, so the flat locus of the stage eventually exhausts `Spec`.  At that stage `R₁ → A₁`
is a flat map of finite type of Noetherian rings — `R₁` is of finite type over `ℤ` and `A₁` of
finite type over `R₁`, so both are Noetherian — and [stacks 0E2E],
`Dualizing.PolynomialPresentation.relativeDualizingComplex_isRelativeDualizingComplex_of_flat`,
says that `ω^•_{A₁/R₁} = φ^!(R₁)` is a relative dualizing complex there.  Base change along
`R₁ → R` is clause (2), in the form
`Dualizing.isRelativeDualizingComplex_baseChange_upperShriek_of_representation`, and gives a
relative dualizing complex for `R → A₁ ⊗_{R₁} R`.  Finally `A₁ ⊗_{R₁} R ≅ A` as `R`-algebras, and
being a relative dualizing complex transports along such an isomorphism, which is
`Dualizing.RelativeExistence.isRelativeDualizingComplex_of_algEquiv` of
`StacksFrontier.RingTheory.Dualizing.RelativeAlgEquivTransport`.

## The bundle `Dualizing.UpperShriekInputs`

Everything above is proved, and `Dualizing.exists_isRelativeDualizingComplex` carries no
hypothesis.  This file still defines the bundle the theorem once carried; it does not mention
`Dualizing.IsRelativeDualizingComplex` or any part of the conclusion.

`Dualizing.UpperShriekInputs` bundles the two standing open inputs of the upper shriek formalism:
`Dualizing.PolynomialEvalDuality`, which is [stacks 0BZH] at the evaluation surjections of
polynomial algebras in one variable and the one input of [stacks 0BZJ]; and
`Dualizing.PolynomialPresentation.ProjectionCompatibility`, the projection-formula compatibility
of [stacks 0E2A] at the square of a presentation, which every case of [stacks 0BZV] carries in
this library.  Only the second is still open, and it is exactly the hypotheses `hProjFib` and
`hProjSelf` of [stacks 0E2E]; the first is proved as `Dualizing.polynomialEvalDuality`, and
`Dualizing.upperShriekInputs_of_projectionCompatibility` of
`StacksFrontier.RingTheory.Dualizing.RelativeExistenceInputs` reduces the bundle to the second
conjunct alone.

It is quantified over the ring data rather than instantiated, because the Noetherian stage
`R₁ → A₁` and its presentation are produced inside the proof and are not available in the
statement.

### The clause-(2) input is proved

This statement does not carry the hypothesis `hbc`, the derived-Hom base-change map of
[stacks 0E1X] at the diagonal square read at the relative dualizing complex the Noetherian stage
produces — `Dualizing.DiagonalDerivedHomBaseChangeAt`, which is what
`Dualizing.isRelativeDualizingComplex_baseChange_at` consumes, the
clause-(2) side being complete at the object this proof reads it at.  The three pieces:

* [stacks 0E1U], `DCAG.RelativelyPerfect.exists_homComplex_representation`, applied at the
  diagonal square to produce the representatives `P^•`, `F^•` and the bounded below complex `E^•`
  — `Dualizing.exists_diagonalHomComplexRepresentation` of
  `StacksFrontier.RingTheory.Dualizing.RelativeBaseChangeDiagonalRepresentation`;
* the degreewise chase on `E^•`, together with its degree-zero generator, which is
  `Dualizing.isRelativeDualizingComplex_baseChange_of_residueFieldVanishing` of
  `StacksFrontier.RingTheory.Dualizing.RelativeBaseChangeDegreeZero`;
* the residue-field vanishing that chase consumes — the vanishing of the cohomology of
  `RHom_{B_𝔭}(A_𝔭, K_𝔭 ⊗ᴸ_{A_𝔭} B_𝔭)` outside degree zero at the residue fields `κ(𝔭)` of the
  base, which is the Noetherian case of the clause itself.  The source takes it from
  [stacks 0BZV] and [stacks 0E2E], and so does
  `Dualizing.isZero_homology_derivedHom_diagonalBaseChangeTarget_upperShriek` of
  `StacksFrontier.RingTheory.Dualizing.RelativeBaseChangeNoetherian`: each `κ(𝔭)` is Noetherian, so
  the base change of `ω^•_{A/R}` to it is a relative dualizing complex by those two tags, whose
  diagonal condition is exactly the vanishing.  What that carries is the projection-formula
  compatibility of [stacks 0E2A] — the same proposition `hUS` already bundles.

The reason the residue-field
vanishing could be discharged where the clause-(2) input could not is that it is read at
`K = ω^•_{A/R} = φ^!(R)` rather than at an arbitrary relative dualizing complex: identifying an
arbitrary one with `φ^!(R)` is [stacks 0E2D], which this library does not have.  The Noetherian
stage of this proof produces `φ^!(R₁)` itself, so no such identification is needed here.

## References

* [Stacks Project, Tag 0E2F](https://stacks.math.columbia.edu/tag/0E2F)
* [Stacks Project, Tag 0E2C](https://stacks.math.columbia.edu/tag/0E2C)
* [Stacks Project, Tag 0E2E](https://stacks.math.columbia.edu/tag/0E2E)
* [Stacks Project, Tag 0E1U](https://stacks.math.columbia.edu/tag/0E1U)
* [Stacks Project, Tag 0BZV](https://stacks.math.columbia.edu/tag/0BZV)
* [Stacks Project, Tag 00R1](https://stacks.math.columbia.edu/tag/00R1)
* [Stacks Project, Tag 02JO](https://stacks.math.columbia.edu/tag/02JO)
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct
open CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- **The Noetherian model of [stacks 0E2F].**  A flat ring map of finite presentation `R → A` is
the base change of a flat ring map of finite presentation `R₁ → A₁` of Noetherian rings along a
ring map `R₁ → R`: there is an isomorphism of `R`-algebras `A₁ ⊗_{R₁} R ≅ A`.

This is the reduction to the Noetherian case of the source.  By [stacks 00R1],
`Algebra.exists_subring_finiteType_int_isPushout_isBaseChange`, `A` is defined over a subring `R₀`
of finite type over `ℤ`; in the directed system of finite type `ℤ`-subalgebras of `R` containing
`R₀` the model becomes flat at some stage `R₁`, by [stacks 02JO],
`Algebra.FiniteTypeSystem.exists_flat_stage`; and `R₁`, `A₁` are Noetherian, being of finite type
over `ℤ`. -/
@[sga "1 VIII 3.6" "(ii) ⇒ (i), partial"]
theorem exists_noetherianFlatModel (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    [Module.Flat R A] [Algebra.FinitePresentation R A] :
    ∃ (R₁ A₁ : Type u) (_ : CommRing R₁) (_ : CommRing A₁) (_ : Algebra R₁ A₁)
      (_ : Algebra R₁ R),
      IsNoetherianRing R₁ ∧ IsNoetherianRing A₁ ∧ Module.Flat R₁ A₁ ∧
        Algebra.FinitePresentation R₁ A₁ ∧
        letI : Algebra R (A₁ ⊗[R₁] R) := Algebra.TensorProduct.rightAlgebra
        Nonempty (A₁ ⊗[R₁] R ≃ₐ[R] A) := by
  classical
  obtain ⟨R₀, A₀, M₀, _, _, _, _, _, _, _, _, f, hftR₀, hftA₀, _, hpush, hbase⟩ :=
    Algebra.exists_subring_finiteType_int_isPushout_isBaseChange (R := R) (S := A) A
  obtain ⟨i, hi⟩ := by
    let : Module A₀ A := (Algebra.toModule : Module A₀ A)
    let : IsScalarTower A₀ A A :=
      IsScalarTower.of_algebraMap_smul fun _ _ => by simp [Algebra.smul_def]
    have hflat (q : PrimeSpectrum A) :
        Module.Flat R (TensorProduct A₀ (Localization.AtPrime q.asIdeal) A₀) :=
      (Module.flat_localizedModule_atPrime_iff_of_isBaseChange (Algebra.linearMap A₀ A)
          (IsBaseChange.linearMap A₀ A) q.asIdeal).mp
        (Module.Flat.of_isLocalizedModule_of_tower (R := R) q.asIdeal.primeCompl
          (LocalizedModule.mkLinearMap q.asIdeal.primeCompl A))
    exact Algebra.FiniteTypeSystem.exists_flat_stage R₀ A₀ A₀ hflat
  let R₁ := Algebra.FiniteTypeSystem.Base R₀ i
  let A₁ := Algebra.FiniteTypeSystem.Ring R₀ A₀ i
  have : Algebra.IsPushout R₁ R A₁ A :=
    Algebra.FiniteTypeSystem.ringToRing_isPushout R₀ A₀ i
  let : Algebra R (A₁ ⊗[R₁] R) := Algebra.TensorProduct.rightAlgebra
  let eComm : A₁ ⊗[R₁] R ≃ₐ[R] R ⊗[R₁] A₁ :=
    AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm R₁ R A₁).toRingEquiv.symm)
      (fun r => by
        apply (Algebra.TensorProduct.comm R₁ R A₁).injective
        change (Algebra.TensorProduct.comm R₁ R A₁)
            (algebraMap R (R ⊗[R₁] A₁) r) =
          algebraMap R (A₁ ⊗[R₁] R) r
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
          Algebra.TensorProduct.comm_tmul]
        rfl)
  let e : A₁ ⊗[R₁] R ≃ₐ[R] A :=
    eComm.trans (Algebra.IsPushout.equiv R₁ R A₁ A)
  let : Algebra A₀ A₁ := Algebra.TensorProduct.rightAlgebra
  let eTensorA₀ : (A₁ ⊗[A₀] A₀) ≃ₗ[A₀] A₁ :=
    (Algebra.TensorProduct.rid A₀ A₀ A₁).toLinearEquiv
  let eTensor : (A₁ ⊗[A₀] A₀) ≃ₗ[R₁] A₁ :=
    { toEquiv := eTensorA₀.toEquiv
      map_add' := eTensorA₀.map_add
      map_smul' := by
        intro r z
        induction z using TensorProduct.inductionOn with
        | tmul x y =>
            change (Algebra.TensorProduct.rid A₀ A₀ A₁)
                (r • (x ⊗ₜ[A₀] y)) =
              r • (Algebra.TensorProduct.rid A₀ A₀ A₁) (x ⊗ₜ[A₀] y)
            rw [TensorProduct.smul_tmul', Algebra.TensorProduct.rid_tmul,
              Algebra.TensorProduct.rid_tmul]
            simp only [Algebra.smul_def]
            ring
        | add x y hx hy =>
            change eTensorA₀ (r • (x + y)) = r • eTensorA₀ (x + y)
            change eTensorA₀ (r • x) = r • eTensorA₀ x at hx
            change eTensorA₀ (r • y) = r • eTensorA₀ y at hy
            simp only [smul_add, eTensorA₀.map_add, hx, hy] }
  have : Module.Flat R₁ A₁ :=
    have : Module.Flat R₁ (A₁ ⊗[A₀] A₀) := hi
    .of_linearEquiv eTensor.symm
  have : IsNoetherianRing R₁ := Algebra.FiniteType.isNoetherianRing ℤ R₁
  have : IsNoetherianRing A₁ := Algebra.FiniteType.isNoetherianRing R₁ A₁
  have : Algebra.FinitePresentation R₁ A₁ :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact ⟨R₁, A₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ⟨e⟩⟩

end Dualizing

end
