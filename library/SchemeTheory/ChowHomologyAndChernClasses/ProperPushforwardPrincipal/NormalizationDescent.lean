/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/ProperPushforwardPrincipal/NormalizationDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormula
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.LocallyFinsupp
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyFinite
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.Divisors.Chow.GysinConstruction.ZeroScheme
public import Mathlib.FieldTheory.FinTrdeg
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalenceDefs
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroSchemePullback.Basic
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.RelativeDimension
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.ChowHomologyAndChernClasses.PrincipalDivisorPushforward.StalkTransport
public import SchemeTheory.ChowHomologyAndChernClasses.ProperPushforwardPrincipal.CurveDeltaDimension
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import SchemeTheory.ChowHomologyAndChernClasses.ProperPushforwardPrincipal.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.Degrees.ZeroCycleDegree
public import SchemeTheory.ChowHomologyAndChernClasses.Setup.JacobsonDimension
public import Mathlib.RingTheory.SimpleRing.Field
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import SchemeTheory.Schemes.Glueing.ProjectiveLineFiniteType
public import SchemeTheory.Schemes.Glueing.ProjectiveLineSeparated
public import SchemeTheory.Varieties.Curve.Defs
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import SchemeTheory.Schemes.Glueing.ProjectiveLinePoints
public import SchemeTheory.ChowHomologyAndChernClasses.ProperPushforwardPrincipal.ToProjectiveLine
public import SchemeTheory.MorphismsOfSchemes.NormalizationBirational.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.Topology.Irreducible
public import SchemeTheory.PropertiesOfSchemes.Normal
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
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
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
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TFAE
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import Mathlib.RingTheory.Polynomial.Subring
public import Preliminaries.CommutativeAlgebra.Henselian.QuasiFinite
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Descent
public import Preliminaries.CommutativeAlgebra.MinimalPrimes.Reduced
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import SchemeTheory.MorphismsOfSchemes.Normalization.TotalFractionRing
public import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme
public import SchemeTheory.MorphismsOfSchemes.AffineAmbientMinimalPrimes.Basic
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.SurjectiveOnStalks
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Existence
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Reduction
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Normal
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.UniversalProperty
public import SchemeTheory.Varieties.Curve.Normalization
public import SchemeTheory.Varieties.Defs.Basic

/-!
# Stacks 02RU: the degree of a principal divisor on a proper curve vanishes

Let `X` be an integral scheme of dimension one, proper over a field `k`. For a nonzero rational
function `f` on `X`,

  `∑_{x ∈ X} ord_x(f) · [κ(x) : k] = 0`.

The normal case is `DCAG.Chow.principalDivisorDegree_eq_zero_of_isNormal`. The general case
descends along the normalization `ν : X^ν ⟶ X`, which is finite (Stacks 0BXR), proper over `k`
(Stacks 0GK4), dominant and birational (Stacks 0BXC), with `X^ν` normal and again of dimension
one. The norm formula of Stacks 02RT, in the form
`DCAG.Chow.principalDivisorDegree_norm`, gives

  `deg div_{X^ν}(F) = deg div_X(Nm(F))`,

and because `ν` is birational the extension `R(X) ⟶ R(X^ν)` is an isomorphism, so the norm of the
image `F` of `f` is `f` itself. The left-hand side vanishes by the normal case.

## Main results

* `DCAG.Chow.bijective_dominantFunctionFieldMap_of_isBirational` — a birational dominant
  morphism of integral schemes induces an isomorphism of function fields.

## Implementation notes

The delta-dimension of the normalization is computed from Stacks 02QO
(`DCAG.Chow.topologicalKrullDim_eq_relativeDimension_toNat`) rather than from a general
statement that a finite surjective morphism preserves dimension: the relative dimension at the
generic point is unchanged because the residue field extension there is an isomorphism, which is
exactly what birationality provides, and over a field the dimension of an integral scheme is that
relative dimension.

The base scheme of `DCAG.Chow.fieldChowSituation k` is `Spec k` definitionally but not
reducibly, so the structure morphism has to be presented at both spellings and the instances
re-registered by hand at the second; that is what the local `let`s in the proof of Stacks 02RU
do.

## References

* [Stacks Project, Tag 02RU](https://stacks.math.columbia.edu/tag/02RU)
* [Stacks Project, Tag 02RT](https://stacks.math.columbia.edu/tag/02RT)
* [Stacks Project, Tag 0BXC](https://stacks.math.columbia.edu/tag/0BXC)
* [Stacks Project, Tag 0BXR](https://stacks.math.columbia.edu/tag/0BXR)
* [Stacks Project, Tag 0GK4](https://stacks.math.columbia.edu/tag/0GK4)
* [Stacks Project, Tag 02QO](https://stacks.math.columbia.edu/tag/02QO)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.Chow

/-! ### Birational morphisms and function fields -/

/-- A birational morphism of integral schemes is an isomorphism on stalks at the generic point. -/
private theorem isIso_stalkMap_genericPoint_of_isBirational {X S : Scheme.{u}} (f : X ⟶ S)
    [IsIntegral X] (hf : IsBirational f) : IsIso (f.stalkMap (genericPoint X)) :=
  hf.2 _ (by rw [genericPoints_eq_singleton]; exact Set.mem_singleton _)

/-- **A birational dominant morphism of integral schemes induces an isomorphism of function
fields.** The extension is the stalk map at the generic point, transported along the
identification of its image with the generic point of the target, and birationality says exactly
that that stalk map is an isomorphism. -/
theorem bijective_dominantFunctionFieldMap_of_isBirational {X S : Scheme.{u}} (f : X ⟶ S)
    [IsIntegral X] [IsIntegral S] [IsDominant f] (hf : IsBirational f) :
    Function.Bijective (dominantFunctionFieldMap f) := by
  have _ := isIso_stalkMap_genericPoint_of_isBirational f hf
  have key : ∀ (z : S) (h : f.base (genericPoint X) = z),
      Function.Bijective ((h ▸ f.stalkMap (genericPoint X)).hom) := by
    intro z h
    cases h
    exact ConcreteCategory.bijective_of_isIso _
  exact key _ _

end DCAG.Chow

end
