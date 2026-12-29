/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/ProjectiveLineDivisorDegree/Degree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyFinite
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import Mathlib.FieldTheory.FinTrdeg
public import SchemeTheory.MorphismsOfSchemes.Dominant.IntegralSchemes
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.ResidueField
public import SchemeTheory.Schemes.BaseChange.Points
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalenceDefs
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.Order.KrullDimension
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import Mathlib.Topology.Spectral.Prespectral
public import SchemeTheory.ChowHomologyAndChernClasses.ProperPushforwardPrincipal.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import SchemeTheory.ChowHomologyAndChernClasses.PrincipalDivisorPushforward.StalkTransport
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import SchemeTheory.Schemes.Glueing.ProjectiveLine
public import SchemeTheory.Schemes.Glueing.ProjectiveLineFiniteType
public import SchemeTheory.Schemes.Glueing.ProjectiveLineSeparated
public import SchemeTheory.Schemes.Glueing.ProjectiveLineUniversallyClosed
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import Mathlib.RingTheory.Polynomial.Ideal
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import SchemeTheory.Divisors.RegularImmersion.FibrePrincipalDictionary
public import Mathlib.Algebra.MvPolynomial.Equiv
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.Divisors.EffectiveCartierComplement
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.MorphismsOfSchemes.Birational.GenericResidueField
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.AdjoinRoot
public import SchemeTheory.ChowHomologyAndChernClasses.ProjectiveLineDivisorDegree.SpecOrder
public import SchemeTheory.ChowHomologyAndChernClasses.Degrees.ZeroCycleDegree
public import SchemeTheory.ChowHomologyAndChernClasses.Setup.JacobsonDimension
public import Mathlib.RingTheory.SimpleRing.Field
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import SchemeTheory.Varieties.Curve.Defs
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormula
import all SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormula
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The degree of a principal divisor on the projective line over a field

Let `k` be a field. This file proves that the degree of a principal divisor on `ℙ¹_k` vanishes:
for every nonzero rational function `h` on `ℙ¹_k`,

  `∑_x ord_x(h) · [κ(x) : k] = 0`.

This is the projective-line case of Stacks 02RU, in the geometric form that the reduction of
Stacks 02RU to the projective line consumes.

The proof is the dictionary between `ℙ¹_k` and the arithmetic of `RatFunc k`:

* the complement of the first affine chart is the single point at infinity
  (`DCAG.Chow.compl_range_affineChart_eq_singleton`), where the residue degree is one, so the
  sum splits as the chart contribution plus the order at infinity;
* the chart contribution is the integer degree of the rational function read in the chart
  coordinate (`DCAG.Chow.finsum_mem_range_ord_mul_residueDegree`);
* the point at infinity is the origin of the *second* chart, so the order there is
  `DCAG.Chow.ordAt Polynomial.X` of the rational function read in the second chart coordinate;
* the two chart readings differ by the inversion of the coordinate — this is the gluing relation
  of `ℙ¹`, `DCAG.Chow.puncturedChartOver_appTop_affineCoordinate_mul` — and for the inversion
  `DCAG.Chow.ordAt_X_eq_neg_intDegree` says that order is minus the integer degree.

## Implementation notes

### The three compatibilities of the chart identification

The two charts are presented as morphisms out of `Spec k[T]` by composing the isomorphism
`DCAG.AlgebraicGeometry.GenericPointDecomposition.affineLineOverIsoSpecPolynomial` with
`DCAG.Chow.affineChart` and `DCAG.Chow.affineYChart`. Three compatibilities of that
isomorphism are taken as hypotheses: that it is an isomorphism over the base, that it carries `T`
to the affine coordinate, and that it carries the origin to the point of `T`. This file does not
depend on how they are proved; they are supplied by
`StacksFrontier.AlgebraicGeometry.Chow.ProjectiveLineDivisorDegree.AffineLineIso`.

### Why the function-field maps are compared through a third scheme

Neither chart reading of a rational function is computable from the other directly: the
comparison happens on the punctured line, where both charts restrict and where the two pullbacks
of the affine coordinate are inverse. `DCAG.Chow.dominantFunctionFieldMap_congr` is what lets
the two factorisations of the one morphism from the punctured line be used interchangeably,
`AlgebraicGeometry.dominantFunctionFieldMap` taking its dominance as an instance argument.

## References

* [Stacks Project, Tag 02RU](https://stacks.math.columbia.edu/tag/02RU)
* [Stacks Project, Tag 01JE](https://stacks.math.columbia.edu/tag/01JE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order TopologicalSpace Polynomial

universe u

namespace DCAG.Chow

/-! ### Two generalities -/

/-- The top open of a nonempty scheme is nonempty. -/
instance nonempty_opens_top (X : Scheme.{u}) [Nonempty X] :
    Nonempty ((⊤ : X.Opens) : Type u) :=
  ⟨⟨‹Nonempty X›.some, trivial⟩⟩

end DCAG.Chow

end
