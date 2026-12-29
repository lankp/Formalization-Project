/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Catenary/Formal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Data.ENat.Monoid
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.PowerSeries.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Support
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.Cotangent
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
public import Mathlib.RingTheory.TensorProduct.Basic
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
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
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.AdicCompletion.OfTensorProductBijective
public import Preliminaries.CommutativeAlgebra.AdicCompletion.FiniteAlgebra
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Flat.LimitExactness
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.TensorLimit
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Catenary
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Localization
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.CoefficientRing
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.PowerSeriesRing
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.RegularSubring
public import Preliminaries.CommutativeAlgebra.DimensionFormula.OneGeneratorStep
public import Preliminaries.CommutativeAlgebra.DimensionFormula.GeneratorInduction
public import Preliminaries.MoreOnAlgebra.Equidimensional.FlatLocal
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic
public import Preliminaries.Topology.Dimension.CatenaryAdditive
public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.CommutativeAlgebra.Localization.AtPrimeQuotient
public import Preliminaries.MoreOnAlgebra.AdicCompletion.PermanenceOfProperties
import SchemeTheory.PropertiesOfSchemes.SchemeTypesAndCatenary.Catenary

@[expose] public section

/-!
# Formally catenary local rings

A local ring is *formally catenary* when, after completion, the quotient by the extension of each
minimal prime has equidimensional spectrum. Formal catenarity is equivalent to universal
catenarity for Noetherian local rings; this is Ratliff's theorem, and both implications are proved
here.

## Implementation notes

The completion is the adic completion at the maximal ideal. The source restricts the definition to
Noetherian local rings, but Noetherianity is not needed to *form* this condition and is therefore
left to the results that use it.

Equidimensionality is spelled topologically, as `TopologicalSpace.Equidimensional` of the prime
spectrum. This is the dominant convention in this repository and the one used by the results in
this section. `Preliminaries.MoreOnAlgebra.Equidimensional.FlatLocal`, which carries Stacks 0AW4,
states its two clauses with its own ring-theoretic `SpecEquidimensional`; the two agree by
`specEquidimensional_iff_equidimensional`, and Stacks 0AW5 consumes Stacks 0AW4 through that
file's `specEquidimensional_quotients_and_isCatenary_of_flat_local`, the topological packaging of
both clauses.

Stacks 0AW3 rests on Stacks 0ALR, the algebraization of a quotient of an adic completion whose
conormal module is annihilated by a power of the ideal; that is
`exists_finiteType_algEquiv_adicCompletion_of_cotangent_annihilated` of
`StacksFrontier.RingTheory.AdicCompletion.Algebraization` and is used through the local
`exists_finiteType_algEquiv_adicCompletion_quotient`.

That completion at the maximal ideal leaves the Krull dimension of a Noetherian local ring
unchanged is Stacks 07NV, taken from `ringKrullDim_adicCompletion_maximalIdeal` in
`Preliminaries.MoreOnAlgebra.AdicCompletion.PermanenceOfProperties`, where the tag is registered.

Completeness of a Noetherian local ring is expressed by precompleteness for its maximal ideal, as
in Stacks 07PJ and 07PX. That a complete Noetherian local ring is universally catenary is
Stacks 032C, and also part of Stacks 07QW, the standard classes of excellent rings; it is proved
here as `isUniversallyCatenary_of_isPrecomplete_maximalIdeal` from the Cohen structure theorem
(`IsLocalRing.exists_isCoefficientRing_and_exists_surjective_mvPowerSeries`) and the
Cohen-Macaulay criterion `Ring.IsUniversallyCatenary.of_isCohenMacaulay_of_support_eq_univ`,
since excellence itself is not part of the conceptual tree.

## References

* [Stacks Project, Tag 0AW2](https://stacks.math.columbia.edu/tag/0AW2)
* [Stacks Project, Tag 0AW3](https://stacks.math.columbia.edu/tag/0AW3)
* [Stacks Project, Tag 0AW5](https://stacks.math.columbia.edu/tag/0AW5)
* [Stacks Project, Tag 0AW6](https://stacks.math.columbia.edu/tag/0AW6)
* [Stacks Project, Tag 032C](https://stacks.math.columbia.edu/tag/032C)
* [Ratliff]
-/

universe u

section FormallyCatenaryIsUniversallyCatenary

open TopologicalSpace IrreducibleClosedsCodim
open scoped TensorProduct

/-! ### Complete Noetherian local rings are universally catenary

This is the part of Stacks 07QW that Stacks 0AW5 consumes, re-derived from the Cohen structure
theorem: a complete Noetherian local ring is a quotient of a power series ring over a field or a
Cohen ring, hence of a regular local ring, and a regular local ring is Cohen-Macaulay with full
support, so Stacks 00NM applies. -/

public theorem isUniversallyCatenary_of_forall_isMaximalCohenMacaulay
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    (hR : ∀ (p : Ideal R) [p.IsPrime],
      Module.IsMaximalCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p)) :
    Ring.IsUniversallyCatenary R := by
  apply Ring.IsUniversallyCatenary.of_isCohenMacaulay_of_support_eq_univ (M := R)
  · intro p _
    let e : LocalizedModule p.asIdeal.primeCompl R ≃ₗ[Localization.AtPrime p.asIdeal]
        Localization.AtPrime p.asIdeal :=
      (IsLocalizedModule.linearEquiv p.asIdeal.primeCompl
        (LocalizedModule.mkLinearMap p.asIdeal.primeCompl R)
        (Algebra.linearMap R (Localization.AtPrime p.asIdeal))).extendScalarsOfIsLocalization
          p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)
    rw [Module.depth_eq_depth_of_linearEquiv _ e, Module.supportDim_eq_of_equiv e,
      Module.supportDim_self_eq_ringKrullDim]
    exact hR p.asIdeal
  · rw [Module.support_eq_zeroLocus,
      Module.annihilator_eq_bot.2 (inferInstance : FaithfulSMul R R),
      PrimeSpectrum.zeroLocus_bot]

@[ega "IV 5.6.4" "special case", ega "IV 7.1.11" "clause (i), special case"]
public theorem isUniversallyCatenary_of_isRegularLocalRing
    (R : Type u) [CommRing R] [IsRegularLocalRing R] : Ring.IsUniversallyCatenary R :=
  isUniversallyCatenary_of_forall_isMaximalCohenMacaulay R fun p _ =>
    ((IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
      R).2).of_isLocalization_atPrime p (Localization.AtPrime p)

/-- **A Noetherian complete local ring is universally catenary.** This is the last assertion of
Stacks 032C, which is registered on `cohen_structure_consequences` in
`StacksFrontier.RingTheory.CompleteLocalRing.QuotientOfRegular`, together with the statements on
power series rings and on quotients of regular local rings that precede it.

By the Cohen structure theorem it is a quotient of a power series ring over a field or over a
Cohen ring, hence of a regular local ring; a regular local ring is Cohen-Macaulay with full
support, so [Stacks, Tag 00NM] applies, and universal catenarity passes to quotients.

Completeness is asked for as precompleteness for the maximal ideal, as in [Stacks, Tag 07PJ]; the
Hausdorff half is automatic for a Noetherian local ring, so a ring carrying
`IsAdicComplete (IsLocalRing.maximalIdeal R) R` satisfies the hypothesis by inference. -/
@[ega "IV 5.2.5" "special case",
  ega "IV 5.6.4" "special case",
  ega "IV 7.1.11" "clause (i), special case",
  ega "IV 7.5.3" "more general"]
theorem isUniversallyCatenary_of_isPrecomplete_maximalIdeal
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsPrecomplete (IsLocalRing.maximalIdeal R) R] : Ring.IsUniversallyCatenary R := by
  have : IsAdicComplete (IsLocalRing.maximalIdeal R) R := IsAdicComplete.mk
  obtain ⟨n, Λ, _, _, hΛ, f, hf⟩ :=
    (IsLocalRing.exists_isCoefficientRing_and_exists_surjective_mvPowerSeries R).2
      (Ideal.fg_of_isNoetherianRing _)
  have : IsRegularLocalRing Λ := by
    rcases hΛ with hΛ | hΛ
    · let : Field Λ := hΛ.toField
      infer_instance
    · have : IsCohenRing Λ := hΛ
      infer_instance
  have : IsRegularLocalRing (MvPowerSeries (Fin n) Λ) := MvPowerSeries.isRegularLocalRing Λ n
  exact Ring.IsUniversallyCatenary.of_surjective hf
    (isUniversallyCatenary_of_isRegularLocalRing (MvPowerSeries (Fin n) Λ))

/-! ### Completion of a quotient -/

/-- A nontrivial quotient of a local ring is local. -/
private instance isLocalRing_quotient_of_nontrivial {R : Type*} [CommRing R] [IsLocalRing R]
    {I : Ideal R} [Nontrivial (R ⧸ I)] : IsLocalRing (R ⧸ I) :=
  .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

end FormallyCatenaryIsUniversallyCatenary
