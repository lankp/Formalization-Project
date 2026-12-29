/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/TotalDerivedExtensionScalarsDualizing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalizationTransport
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Flat.LimitExactness
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.TensorLimit
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.PowerSeriesSurjection
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
public import Preliminaries.CommutativeAlgebra.Jacobson.Ideal
public import Mathlib.RingTheory.AdicCompletion.Algebra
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
public import Mathlib.RingTheory.WittVector.IsPoly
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
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.MoreOnAlgebra.Dualizing.Complex
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UbiquityDualizingComplexes.FlatBaseChange
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotientBijective
import all DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.FiniteInjectiveDimension
import all DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.Homothety
import all DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.EndomorphismUnit
import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.IsDualizingComplex

/-!
# Dualizing complexes under the total derived functor of extension of scalars

[Stacks, Tag 0A7G] (`Dualizing.isDualizingComplex_localization`) and [Stacks, Tag 0DWD]
(`Dualizing.isDualizingComplex_adicCompletion`) are stated for
`DCAG.PseudoCoherence.derivedExtensionScalars` and for
`(ModuleCat.extendScalars _).mapDerivedCategory` respectively. Neither is the functor that the
base change of an `Ext` system along a localization or a completion produces: that one is
`(CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars _).functor`, the second
factor of `derivedExtensionScalars` on its own, which is the spelling appearing in
`DCAG.Algebraization.dualizingExtSystemLocalizationNatIso` and in
`DCAG.Algebraization.dualizingExtSystemAdicCompletionNatIso`.

This file states both tags at that functor. Nothing new is proved: when extension of scalars is
exact the comparison of the total derived functor is invertible, which is
`Dualizing.totalDerivedExtensionScalarsIsoExtendScalars`, and transporting along it is
`Dualizing.isDualizingComplex_of_iso`.

## Main results

* `Dualizing.isDualizingComplex_totalDerivedExtensionScalars_isLocalization` —
  [Stacks, Tag 0A7G] at `(totalDerivedExtensionScalars (algebraMap A B)).functor` for `B` a
  localization of `A`.

## Implementation notes

Exactness of extension of scalars is not taken as a hypothesis: it is available from flatness in
both cases, by `IsLocalization.flat` and by `AdicCompletion.flat_of_isNoetherian`, through
`extendScalars_preservesFiniteLimits_of_flat'`. Since
`CategoryTheory.Functor.mapDerivedCategory` takes that exactness as an instance argument, the
two tags are applied inside the proofs, where the instance has been introduced.

No `@[stacks]` attribute appears below: 0A7G and 0DWD are both already attributed, at
`library/Preliminaries/MoreOnAlgebra/Dualizing/Complex.lean:1061` and
`StacksFrontier/RingTheory/Dualizing/UbiquityDualizingComplexes/AdicCompletion.lean:92`; what is
new here is a change of functor, which carries no tag of its own.

## References

* [Stacks Project, Tag 0A7G](https://stacks.math.columbia.edu/tag/0A7G)
* [Stacks Project, Tag 0DWD](https://stacks.math.columbia.edu/tag/0DWD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- **Stacks Project, Tag 0A7G**, read at the total derived functor of degreewise extension of
scalars: the derived extension of a dualizing complex to a localization is a dualizing complex
over the localized ring. -/
theorem isDualizingComplex_totalDerivedExtensionScalars_isLocalization {A B : Type u}
    [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A] (S : Submonoid A)
    [IsLocalization S B] (K : DerivedCategory (ModuleCat.{u} A)) (hK : IsDualizingComplex K) :
    letI : IsNoetherianRing B := IsLocalization.isNoetherianRing S B inferInstance
    IsDualizingComplex
      ((totalDerivedExtensionScalars.{u, u, u} (algebraMap A B)).functor.obj K) :=
  let : IsNoetherianRing B := IsLocalization.isNoetherianRing S B inferInstance
  let : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)) :=
    extendScalars_preservesFiniteLimits_of_flat'.{u, u} _
      (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat B S))
  isDualizingComplex_of_iso
    ((totalDerivedExtensionScalarsIsoExtendScalars (algebraMap A B)).app K).symm
    (isDualizingComplex_extendScalars_of_isLocalization S K hK)

end Dualizing

end
