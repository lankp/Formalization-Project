/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/FunctionFieldCategories.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import Mathlib.CategoryTheory.ObjectProperty.Opposite
public import Mathlib.CategoryTheory.Widesubcategory
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.AlgebraicCurves.GenusCurve.BaseChange
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import SchemeTheory.PropertiesOfSchemes.Regular
public import SchemeTheory.Varieties.Curve.Defs
public import SchemeTheory.Varieties.Defs.Projective
public import SchemeTheory.ConstructionsOfSchemes.FunctionField.DominantMap
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Reduction
public import SchemeTheory.Schemes.Reduction
public import SchemeTheory.Varieties.GeometricIrreducibleComponents.FunctionField
public import SchemeTheory.Varieties.Geometrically.ProperGlobalSections
public import SchemeTheory.Varieties.Smooth.GeometricallyReducedFibres
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.MorphismsOfSchemes.DimensionFormula.FunctionField
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionDominant
public import SchemeTheory.MorphismsOfSchemes.HProjective.Basic
public import SchemeTheory.Varieties.HQuasiProjectiveDimensionOne.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.HProjective
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Basic
public import SchemeTheory.Varieties.Defs.Dimension.Trdeg
public import Preliminaries.Topology.Dimension.DimensionLEOne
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
public import SchemeTheory.MorphismsOfSchemes.NormalizationBirational.Basic
public import SchemeTheory.Varieties.Curve.Normalization
public import SchemeTheory.Varieties.Defs.Basic
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import SchemeTheory.Varieties.AmpleDimensionOne.Basic
public import SchemeTheory.Varieties.CurveLocalRing.Basic
public import SchemeTheory.MorphismsOfSchemes.Closure.SchemeTheoreticallyDense
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.RingTheory.Valuation.ValuationRing
public import SchemeTheory.MorphismsOfSchemes.Valuative.GermInjective
public import SchemeTheory.Varieties.Curve.ProjectiveCompletion
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.MorphismsOfSchemes.Proper.Projective
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import SchemeTheory.Varieties.Curve.ProjectiveCompletionDiscreteValuation
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.ClosedPointRegularity
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.LocalDimensionCriterion
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Separable.PerfectField
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom
public import Preliminaries.CommutativeAlgebra.KrullDimension.BaseChange
public import Preliminaries.CommutativeAlgebra.RingHom.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Syntomic.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.LocusBaseChange
public import Preliminaries.CommutativeAlgebra.Separable.Defs
public import SchemeTheory.Varieties.Varieties.FunctionFieldEquivalence.Basic
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.AlgebraicGeometry.Birational.Composition
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.LocallyNoetherian
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import SchemeTheory.MorphismsOfSchemes.Birational.GenericPointMapComponents
public import SchemeTheory.MorphismsOfSchemes.Birational.GenericPointMapInjective
public import SchemeTheory.MorphismsOfSchemes.Valuative.LocalExtensionFinitePresentation

/-!
# Curves, their function fields, and their proper models

Let `k` be a field. **Stacks Project, Tag 0BY1** asserts that six categories are canonically
equivalent:

1. finitely generated field extensions `K/k` of transcendence degree one;
2. curves over `k` and dominant rational maps;
3. normal projective curves over `k` and nonconstant morphisms;
4. nonsingular projective curves over `k` and nonconstant morphisms;
5. regular projective curves over `k` and nonconstant morphisms;
6. normal proper curves over `k` and nonconstant morphisms.

This file builds the six categories and the comparisons between them that the source's proof
supplies. The source organises the proof as follows: (1) and (2) are compared by restricting the
anti-equivalence of Stacks 0BXN to transcendence degree one; (3), (4), (5) and (6) are *the same*
category, since "nonsingular" and "regular" are synonyms, since normality and regularity agree
for curves (Stacks 0BX2), and since a proper curve is projective (Stacks 0A26); and the
comparison of (3) with (2) is a fully faithful functor, Stacks 0BXZ, which is essentially
surjective because every finitely generated field extension of transcendence degree one is the
function field of a normal projective curve. Everything in that list is proved below, essential
surjectivity included; see "Essential surjectivity".

## Main definitions

* `AlgebraicGeometry.NormalProjectiveCurve` — category (3).
* `AlgebraicGeometry.NonsingularProjectiveCurve` — category (4).
* `AlgebraicGeometry.RegularProjectiveCurve` — category (5).
* `AlgebraicGeometry.NormalProperCurve` — category (6).
* `AlgebraicGeometry.normalProjectiveCurveToCurve` — the functor (3) → (2).

## Main results

* `AlgebraicGeometry.curveEquivalenceFinitelyGeneratedFieldExtensionTrdegOneOpposite`:
  categories (1) and (2) are anti-equivalent.
* `AlgebraicGeometry.normalProjectiveCurveEquivalenceRegularProjectiveCurve`: categories (3)
  and (5) are the same.
* `AlgebraicGeometry.nonsingularProjectiveCurveEquivalenceRegularProjectiveCurve`: categories (4)
  and (5) are the same.
* `AlgebraicGeometry.normalProjectiveCurveEquivalenceNormalProperCurve`: categories (3) and (6)
  are the same.
* `AlgebraicGeometry.isProjectiveMorphism_of_isProper_of_isCurve`: a proper curve over a field is
  H-projective, the case of Stacks 0A26 that the previous item needs, with no hypothesis carried.
* `AlgebraicGeometry.normalProjectiveCurveToCurveFullyFaithful`: the functor (3) → (2) is fully
  faithful.
* `AlgebraicGeometry.exists_isCurve_isProjectiveMorphism_isOpenImmersion`: a curve over `k` is a
  dense open subscheme of a projective curve over `k`, with nothing carried.
* `AlgebraicGeometry.normalProjectiveCurveToCurve_essSurj`: the functor (3) → (2) is essentially
  surjective — every curve is birational to a normal projective curve.

## Implementation notes

Category (2) is a full subcategory of `AlgebraicGeometry.Variety`, the category of varieties over
`k` and dominant rational maps underlying Stacks 0BXN, cut out by the property of being a curve;
category (1) is the corresponding full subcategory of
`AlgebraicGeometry.FinitelyGeneratedFieldExtension`, cut out by having transcendence degree one.
The anti-equivalence between them is therefore *literally* the restriction of the one of
Stacks 0BXN, obtained from `CategoryTheory.Equivalence.congrFullSubcategory`, and no new functor
is built.

Categories (3)–(6) are full subcategories of one and the same category — the schemes over `k`
with nonconstant morphisms over `k`, `AlgebraicGeometry.SchemeOverNonconstant`, a wide
subcategory of `CategoryTheory.Over (Spec k)` — so the source's assertion that they are the same
category is formalized by the statement that the *inclusions* of these full subcategories are
equivalences. Those inclusions are the identity on underlying schemes and on morphisms, which is
the strongest available reading of "the categories are the same".

A nonconstant morphism is formalized as a dominant one, `AlgebraicGeometry.IsDominant` of the
underlying morphism of schemes. This is the reading the source's own proof uses: it takes a
nonconstant morphism of nonsingular projective curves to be one carrying the generic point of the
source to the generic point of the target, which for morphisms of integral schemes is exactly
dominance.

Categories (4) and (5) are the same *type*, not merely equivalent types: "nonsingular" and
"regular" are synonyms, Stacks 02IS, and this library has one predicate
`AlgebraicGeometry.IsRegular` formalizing both. So
`AlgebraicGeometry.NonsingularProjectiveCurve` is a reducible abbreviation for
`AlgebraicGeometry.RegularProjectiveCurve` and the comparison is `CategoryTheory.Equivalence.refl`.
The content of the source's claim here is the synonymy of two words, which is a matter of
terminology and not a separately formalizable mathematical statement.

Projectivity is `AlgebraicGeometry.IsProjectiveMorphism`, H-projectivity, which is what
`AlgebraicGeometry.IsProjectiveVariety` adds to being a variety; being a curve already supplies
the variety hypotheses, so the object properties are stated as a conjunction of
`AlgebraicGeometry.IsCurve` with the bare projectivity or properness of the structure morphism
rather than with the bundled variety classes.

Everything proved here is unconditional. The comparison of (3) with (6) needs the source's step
"a proper curve is projective" only for a *curve*, which is integral of dimension exactly one;
that step is `AlgebraicGeometry.isProjectiveMorphism_of_isProper_of_isCurve`, which takes
Tag 0A25 in its integral case
`DCAG.HQuasiProjectiveDimensionOne.isHQuasiProjective_of_isIntegral`, run off
[Stacks, Tag 09ND]. Tag 0A25 also holds in general, as
`DCAG.HQuasiProjectiveDimensionOne.isHQuasiProjective_of_dimension_le_one`, from
[Stacks, Tag 09NZ],
`DCAG.AmpleNoetherianDimensionOne.exists_isAmple_of_isNoetherian_of_topologicalKrullDim_le_one`.

## Essential surjectivity

Essential surjectivity of `AlgebraicGeometry.normalProjectiveCurveToCurve` — the source's final
paragraph, that every finitely generated field extension of `k` of transcendence degree one is
the function field of a normal projective curve — is proved by the route of the source's own
remark: compactify, then normalize.

A curve `X` over `k` is a dense open subscheme of a projective curve `Y` over `k`, which is
Stacks 0BXV — the completion
`DCAG.CurveProjectiveCompletion.exists_projective_completion_aux_of_isHQuasiProjective` —
together with the observation that the compactification of a curve is again a curve. Nothing is
carried there: the only input of Stacks 0BXV beyond its own hypotheses is Stacks 0A25, supplied
here in its integral case `DCAG.HQuasiProjectiveDimensionOne.isHQuasiProjective_of_isIntegral`,
exactly as for Tag 0A26 above. Both tags hold in full generality as well, as
`DCAG.HQuasiProjectiveDimensionOne.isHQuasiProjective_of_dimension_le_one` and
`DCAG.CurveProjectiveCompletion.exists_projective_completion_of_dimension_le_one`. The
normalization of `Y` is then a normal proper curve over `k` — a variety by
Stacks 0BXR, proper by Stacks 0GK4 since the normalization morphism is finite, and
one-dimensional because the normalization morphism is birational — hence a normal *projective*
curve by `AlgebraicGeometry.isProjectiveMorphism_of_isProper_of_isCurve`.

Both the open immersion and the normalization morphism are dominant and induce isomorphisms of
function fields, so both become isomorphisms in category (2): the function-field functor of
Stacks 0BXN is fully faithful, so it reflects isomorphisms, and that is how the birational
identification of the normal projective curve with `X` is produced, in
`AlgebraicGeometry.varietyIsoOfIsIsoFunctionFieldMap`.

## References

* [Stacks Project, Tag 0BY1](https://stacks.math.columbia.edu/tag/0BY1)
* [Stacks Project, Tag 0BXN](https://stacks.math.columbia.edu/tag/0BXN)
* [Stacks Project, Tag 0BXZ](https://stacks.math.columbia.edu/tag/0BXZ)
* [Stacks Project, Tag 0BX2](https://stacks.math.columbia.edu/tag/0BX2)
* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
* [Stacks Project, Tag 0A26](https://stacks.math.columbia.edu/tag/0A26)
* [Stacks Project, Tag 02IS](https://stacks.math.columbia.edu/tag/02IS)
* [Stacks Project, Tag 09NZ](https://stacks.math.columbia.edu/tag/09NZ)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k]

/-! ### Categories (3) and (6) are the same category -/

/-- **A proper curve over a field is H-projective**, with nothing carried.

This is the case of Stacks 0A26 that the proof of Stacks 0BY1 uses. A curve is an *integral*
scheme of dimension exactly one, and for those Tag 0A25 is
`DCAG.HQuasiProjectiveDimensionOne.isHQuasiProjective_of_isIntegral`, whose ample sheaf is the
one of [Stacks, Tag 09ND]. Tag 0A25 holds in general too, as
`DCAG.HQuasiProjectiveDimensionOne.isHQuasiProjective_of_dimension_le_one`, with its
ample sheaf from [Stacks, Tag 09NZ],
`DCAG.AmpleNoetherianDimensionOne.exists_isAmple_of_isNoetherian_of_topologicalKrullDim_le_one`.
Properness then upgrades
H-quasi-projectivity to H-projectivity, which is clause (2) of [Stacks, Tag 0BCL],
`AlgebraicGeometry.isProjectiveMorphism_iff_isHQuasiProjective_and_isProper`. -/
@[ega "II 7.4.12" "special case"]
theorem isProjectiveMorphism_of_isProper_of_isCurve (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsCurve k f] [IsProper f] :
    IsProjectiveMorphism f :=
  (isProjectiveMorphism_iff_isHQuasiProjective_and_isProper (f := f)).mpr
    ⟨DCAG.HQuasiProjectiveDimensionOne.isHQuasiProjective_of_isIntegral f
      (IsCurve.topologicalKrullDim_eq_one (k := k) (f := f)), inferInstance⟩

end AlgebraicGeometry

end
