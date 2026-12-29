/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/OpenImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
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
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Preliminaries.MoreOnAlgebra.KInjective.ChangeOfRings
public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.Defs
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.RingEquivIso

/-!
# Upper shriek along a map whose spectrum map is an isomorphism

[Stacks, Tag 0C0H] computes the algebraic upper shriek functor of a map `φ : R → R'` with
`Spec(R') → Spec(R)` an open immersion: it is derived base change `- ⊗_R^L R'`.  This file
proves the case in which that open immersion is an isomorphism, that is the case of a
bijective ring homomorphism.

## Implementation notes

For a bijective `f` the zero-variable presentation `MvPolynomial (Fin 0) R ≃+* R → S`
presents `f`, and for it upper shriek is the shift-free composite of derived base change
along `MvPolynomial.C` with `RHom` along the surjection.  Both are then identified with
derived base change along `f` by uniqueness of adjoints: derived base change along
`MvPolynomial.C` is left adjoint to restriction, `RHom` along a bijective map is the inverse
of the restriction equivalence hence also a left adjoint to restriction, and restriction
along `f` factors as the composite of the two restrictions.

Passing from the zero-variable presentation to an arbitrary one is [Stacks, Tag 0BZJ], which
this library proves only under the hypothesis `Dualizing.PolynomialEvalDuality`; that
hypothesis is therefore carried here too.

The Noetherian hypothesis of the source is not needed for this case and is omitted.  Of the
remaining content of Tag 0C0H, localization at one element *is* proved, in
`StacksFrontier.RingTheory.Dualizing.UpperShriek.LocalizationAway`
(`Dualizing.nonempty_upperShriekFunctor_iso_derivedTensorProduct_away`, with nothing carried);
it is not proved here, and it is stated with `- ⊗_R^L R_f` read as derived tensor product with
the unit object rather than as the total left derived functor of extension of scalars used
below, so neither statement subsumes the other.  The general affine open immersion is
proved in `DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FlatEpimorphism`, as
`Dualizing.nonempty_upperShriekFunctor_iso_derivedTensorProduct_of_isOpenImmersion`, which carries
the tag; the statement here is the special case in the shape of a total left derived functor of
extension of scalars, and carries no attribute.

## References

* [Stacks Project, Tag 0C0H](https://stacks.math.columbia.edu/tag/0C0H)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

/-- The adjunction between a total left derived model of extension of scalars and derived
restriction of scalars, with the universal property supplied as an explicit argument. -/
private noncomputable def adjunctionOfModel {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S)
    (F : DerivedCategory (ModuleCat.{max v u} R) ⥤ DerivedCategory (ModuleCat.{max v u} S))
    (alpha : DerivedCategory.Q ⋙ F ⟶
      (ModuleCat.extendScalars.{u, u, max v u} f).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (hF : F.IsLeftDerivedFunctor alpha
      (HomologicalComplex.quasiIso (ModuleCat.{max v u} R) (ComplexShape.up ℤ))) :
    F ⊣ (ModuleCat.restrictScalars.{max v u} f).mapDerivedCategory :=
  letI := hF
  CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction.{u, u, v} f F alpha

private theorem mapDerivedCategory_isEquivalence
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] (e : C ≌ D) [e.functor.Additive] :
    e.functor.mapDerivedCategory.IsEquivalence := by
  let Φ := e.functor.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism (ComplexShape.up ℤ)
  let : Φ.functor.IsEquivalence :=
    (e.mapHomologicalComplex (ComplexShape.up ℤ)).isEquivalence_functor
  let : Φ.IsInduced := by
    refine ⟨?_⟩
    ext X Y f
    exact HomologicalComplex.quasiIso_map_iff_of_preservesHomology f e.functor
  let : Φ.IsLocalizedEquivalence := Φ.isLocalizedEquivalence_of_isInduced
  let : CatCommSq Φ.functor DerivedCategory.Q DerivedCategory.Q e.functor.mapDerivedCategory :=
    ⟨e.functor.mapDerivedCategoryFactors.symm⟩
  exact Φ.isEquivalence DerivedCategory.Q DerivedCategory.Q _

end Dualizing

end
