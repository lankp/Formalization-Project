/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/DerivedReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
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

@[expose] public section

/-!
# Functoriality of derived reduction, and descent of perfectness

Derived extension of scalars is a left derived functor, so it is only functorial up to canonical
isomorphism: for `f : R →+* S` and `g : S →+* T` the composite of the two total derived
extension-of-scalars functors is isomorphic to the one attached to `g ∘ f`, but not equal to it.
This module constructs those comparison isomorphisms and uses them to move perfectness along
reductions modulo ideals.

Two consequences are recorded. First, perfectness of `K ⊗_R^L S` implies perfectness of `K`
whenever `f : R → S` is surjective with nilpotent kernel: factoring `f` through `R ⧸ ker f` turns
this into [stacks 07LU]. Second, for `I ≤ J` the reduction of `K` modulo `J` is the reduction
modulo `J ⧸ I` of the reduction modulo `I`, so perfectness modulo `J` is inherited by the iterated
reduction; the identification of `(R ⧸ I) ⧸ (J ⧸ I)` with `R ⧸ J` is
`DoubleQuot.quotQuotEquivQuotOfLE`.

## Main results

* `DCAG.Perfect.derivedRestrictScalarsComp`: derived restriction of scalars is
  functorial.
* `DCAG.Perfect.derivedExtensionScalarsComp`: the comparison isomorphism
  `(- ⊗_R^L S) ⊗_S^L T ≅ - ⊗_R^L T`.

## Implementation notes

The comparison isomorphisms are produced from uniqueness of left adjoints rather than from
uniqueness of left derived functors: derived extension of scalars along `f` is left adjoint to
derived restriction of scalars along `f` ([stacks 0GMT]), restriction of scalars *is* functorial
on the nose up to the canonical isomorphism `derivedRestrictScalarsComp`, and a composite of left
adjoints is left adjoint to the composite of the right adjoints. Two left adjoints of one functor
agree, whence the comparison.

The ring universes are tied together (`R`, `S`, `T` all in `Type u`) because the derived
extension-of-scalars datum `totalDerivedExtensionScalars.{u, u, v}` used throughout acts on
`R`-modules in the universe `max u v`, which must be the same universe on both sides of a
composition.

## References

* [The Stacks Project, Tag 064H](https://stacks.math.columbia.edu/tag/064H)
* [The Stacks Project, Tag 07LU](https://stacks.math.columbia.edu/tag/07LU)
* [The Stacks Project, Tag 0GMT](https://stacks.math.columbia.edu/tag/0GMT)
-/

universe u v

open CategoryTheory CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.Perfect

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- Derived restriction of scalars is functorial: restricting along `g` and then along `f` is
restricting along `g ∘ f`. Restriction of scalars is exact, so this is the descent to derived
categories of the corresponding isomorphism of termwise functors. -/
noncomputable def derivedRestrictScalarsComp (f : R →+* S) (g : S →+* T) :
    (ModuleCat.restrictScalars.{max u v} g).mapDerivedCategory ⋙
      (ModuleCat.restrictScalars.{max u v} f).mapDerivedCategory ≅
        (ModuleCat.restrictScalars.{max u v} (g.comp f)).mapDerivedCategory := by
  let F := ModuleCat.restrictScalars.{max u v} g
  let G := ModuleCat.restrictScalars.{max u v} f
  let H := ModuleCat.restrictScalars.{max u v} (g.comp f)
  exact Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} T) (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ F.mapDerivedCategory ⋙ G.mapDerivedCategory)
    (DerivedCategory.Q ⋙ H.mapDerivedCategory)
    (F.mapDerivedCategory ⋙ G.mapDerivedCategory) H.mapDerivedCategory
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F.mapDerivedCategoryFactors _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ G.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.mapHomologicalComplexCompIso
        (ModuleCat.restrictScalarsComp f g).symm (ComplexShape.up ℤ)) _ ≪≫
      H.mapDerivedCategoryFactors.symm)

/-- Derived extension of scalars is functorial up to canonical isomorphism: extending along `f`
and then along `g` agrees with extending along `g ∘ f`. Both are left adjoint to derived
restriction of scalars along `g ∘ f`, by [stacks 0GMT] and `derivedRestrictScalarsComp`. -/
noncomputable def derivedExtensionScalarsComp (f : R →+* S) (g : S →+* T) :
    (totalDerivedExtensionScalars.{u, u, v} f).functor ⋙
      (totalDerivedExtensionScalars.{u, u, v} g).functor ≅
        (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).functor := by
  let Df := totalDerivedExtensionScalars.{u, u, v} f
  let Dg := totalDerivedExtensionScalars.{u, u, v} g
  let Dh := totalDerivedExtensionScalars.{u, u, v} (g.comp f)
  let af := @derivedExtensionScalarsAdjunction.{u, u, v}
    R S _ _ f _ _ Df.functor Df.comparison Df.isLeftDerived
  let ag := @derivedExtensionScalarsAdjunction.{u, u, v}
    S T _ _ g _ _ Dg.functor Dg.comparison Dg.isLeftDerived
  let ah := @derivedExtensionScalarsAdjunction.{u, u, v}
    R T _ _ (g.comp f) _ _ Dh.functor Dh.comparison Dh.isLeftDerived
  exact Adjunction.leftAdjointUniq
    ((af.comp ag).ofNatIsoRight (derivedRestrictScalarsComp f g)) ah

end DCAG.Perfect

end
