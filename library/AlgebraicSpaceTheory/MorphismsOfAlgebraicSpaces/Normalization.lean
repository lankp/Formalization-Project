/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Normalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomEffectiveDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.FiniteDescentFromAffine
public import SchemeTheory.Descent.LocalProperties.IrreducibleComponents
public import SchemeTheory.Descent.LocalProperties.Nagata
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import SchemeTheory.FundamentalGroupsOfSchemes.Descent.EtaleLocal.Normal
public import SchemeTheory.Descent.LocalOnSource.Fpqc
public import SchemeTheory.Descent.LocalProperties.Criterion
public import SchemeTheory.Descent.FiniteLocallyFree.FpqcDescent
public import SchemeTheory.MoreOnMorphisms.NormalMorphism
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.Fields.Flat.FaithfullyFlat.Basic
public import SchemeTheory.Varieties.Geometrically.BaseChange
public import SchemeTheory.Varieties.Geometrically.NormalTFAE
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.FaithfullyFlatDescent
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.Data.List.TFAE
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import SchemeTheory.Varieties.Morphisms.CohenMacaulay.FieldExtensionStalk
public import SchemeTheory.Varieties.Geometrically.Normal
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.Defs
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TFAE
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import SchemeTheory.MoreOnMorphisms.FppfLocalTarget
public import SchemeTheory.Varieties.Defs.Dimension.NoetherianFibre
public import SchemeTheory.Descent.Morphisms.SyntomicScheme
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Normalization
public import SchemeTheory.Divisors.GenericPointGluing.GenericPoints
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.Normalization.BirationalIsIso
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.Varieties.Varieties.FunctionFieldEquivalence.Basic
public import SchemeTheory.MorphismsOfSchemes.Normalization.RelativeGenericPoints
public import Mathlib.AlgebraicGeometry.Fiber
public import SchemeTheory.MorphismsOfSchemes.Normalization.FlatCodimensionZero
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.Basic
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Normal
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Reduction
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.UniversalProperty
public import SchemeTheory.MorphismsOfSchemes.NormalizationBirational.Basic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CodimensionZeroPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFiniteTfae
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleLocalHom
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import SchemeTheory.MorphismsOfSchemes.Normalization.Affine
public import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Finiteness.Descent
public import Mathlib.RingTheory.Smooth.IntegralClosure
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Flat.LimitExactness
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.TensorLimit
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.PowerSeriesSurjection
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
public import Preliminaries.CommutativeAlgebra.AnalyticallyUnramified.Defs
public import Preliminaries.CommutativeAlgebra.Flat.ReducedFibres
public import Preliminaries.CommutativeAlgebra.Nagata.CompleteLocalRing
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Nagata.IntegralClosure
public import Preliminaries.Topology.Dimension.DimensionFunctionObstruction
public import Preliminaries.Topology.Noetherian.QuasiCompactLocally
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFiniteEtaleLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.EtaleAtPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSiteObject
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedFactorThroughClosedSubspace
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.Topology.Irreducible
public import SchemeTheory.MorphismsOfSchemes.AffinePushforwardStalk.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.CategoryTheory.Presentable.Directed
public import Mathlib.FieldTheory.CardinalEmb
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.RingTheory.Adjoin.Field
public import Mathlib.RingTheory.Etale.QuasiFinite
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import Mathlib.RingTheory.Polynomial.Subring
public import Preliminaries.CommutativeAlgebra.Henselian.QuasiFinite
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Descent
public import Preliminaries.CommutativeAlgebra.MinimalPrimes.Reduced
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import SchemeTheory.MorphismsOfSchemes.Normalization.TotalFractionRing
public import SchemeTheory.MorphismsOfSchemes.AffineAmbientMinimalPrimes.Basic
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.SurjectiveOnStalks
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Existence
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import SchemeTheory.Varieties.Curve.Normalization
public import SchemeTheory.Varieties.Defs.Basic
public import Preliminaries.Topology.Irreducible.GenericPoints

/-!
# Normalization of an algebraic space

An algebraic space over a scheme `S` can be normalized as soon as its étale scheme charts have
finitely many irreducible components over every quasi-compact open; this is the condition
`AlgebraicGeometry.Space.HasLocallyFiniteIrreducibleComponents`. This file gives equivalent forms
of that condition and two sufficient conditions for it. For any normalization datum
`AlgebraicGeometry.Space.NormalizationData` it proves that the normalization is normal, that the
normalization morphism is integral and surjective, bijects points of codimension zero and is
universal among morphisms from normal algebraic spaces preserving codimension zero, that it is
finite for a Nagata algebraic space, and that it factors through any closed subspace carrying every
point.

## Main results

* `Space.isIntegralHom_iff_etaleChart` and `Space.isFinite_iff_etaleChart`: a morphism of algebraic
  spaces is integral, respectively finite, exactly when its base change along some surjective étale
  scheme chart of the target is.

## References

* [Stacks Project, Tag 03ZQ](https://stacks.math.columbia.edu/tag/03ZQ)
* [Stacks Project, Tag 0BB1](https://stacks.math.columbia.edu/tag/0BB1)
* [Stacks Project, Tag 0BB2](https://stacks.math.columbia.edu/tag/0BB2)
* [Stacks Project, Tag 0BB3](https://stacks.math.columbia.edu/tag/0BB3)
* [Stacks Project, Tag 0BB4](https://stacks.math.columbia.edu/tag/0BB4)
* [Stacks Project, Tag 0BB5](https://stacks.math.columbia.edu/tag/0BB5)
* [Stacks Project, Tag 0GMB](https://stacks.math.columbia.edu/tag/0GMB)
* [Stacks Project, Tag 0GMC](https://stacks.math.columbia.edu/tag/0GMC)
* [Stacks Project, Tag 0GMD](https://stacks.math.columbia.edu/tag/0GMD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Finiteness of the irreducible components of the quasi-compact opens of a scheme is an
étale-local property of schemes. -/
@[sga "7 VIII 6.4" "special case"]
private instance finiteIrreducibleComponents_isLocal_etale :
    ObjectProperty.IsLocal
      (fun X : Scheme.{u} =>
        ∀ V : X.Opens, IsCompact (V : Set X) → (irreducibleComponents V).Finite)
      Scheme.etalePrecoverage :=
  ObjectProperty.IsLocal.of_le Scheme.etalePrecoverage_le_fppfPrecoverage

/-! ### Integral and finite morphisms on an étale chart -/

/-- A morphism of algebraic spaces over `S` is integral exactly when its base change along some
surjective étale morphism from a representable presheaf onto its target is integral. -/
@[stacks 03ZQ "integral: conditions (2) and (3)"]
theorem isIntegralHom_iff_etaleChart {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) :
    IsIntegralHom B S hS f ↔
      ∃ (V : BigFppfOver B S hS) (g : yoneda.obj V ⟶ Y),
        (MorphismProperty.inverseImage
          (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf g ∧
        (MorphismProperty.inverseImage
          (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf g ∧
          IsIntegralHom B S hS (pullback.snd f g) :=
  have _hri : MorphismProperty.RespectsIso
      (@AlgebraicGeometry.IsIntegralHom.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  holdsOnAffineBaseChange_iff_exists_etaleChart B S hS isZariskiLocalAtTarget_isIntegralHom
    (fun p hp hZ ↦ isAffine_of_isIntegralHom p hp hZ)
    (isEffectiveDescentAlongSurjectiveEtale_isIntegralHom_of_isAffineHom
      (isEffectiveDescentAlongSurjectiveEtale_isAffineHom B S hS)) hX hY f

end AlgebraicGeometry.Space

end
