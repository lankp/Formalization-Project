/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/WeilCohomology/FurtherProperties/RationalPointsCurveJacobian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.AlgebraicCurves.NodalUnramifiedSingularSubscheme
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.LocallyNoetherian
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Comp
public import Mathlib.AlgebraicGeometry.Group.Abelian
public import Mathlib.AlgebraicGeometry.Group.Smooth
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Rank
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.LocalAtTarget
public import SchemeTheory.GroupoidSchemes.AbelianVariety
public import SchemeTheory.GroupoidSchemes.OverField.AbelianVariety
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField

public import SchemeTheory.PicardSchemesOfCurves.CurveChowZeroDivisor
public import SchemeTheory.PicardSchemesOfCurves.HilbertSchemeSmoothness
public import SchemeTheory.Varieties.ProperSectionsGeom.ReducedConnected
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.Order.KrullDimension
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Limits
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Mathlib.FieldTheory.FinTrdeg
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalenceDefs
public import Mathlib.Topology.Spectral.Prespectral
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
public import Mathlib.RingTheory.Radical.NatInt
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
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.RingTheory.Trace.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation.Base
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Trace.Defs
public import Preliminaries.CommutativeAlgebra.Artinian.Basic

public import Preliminaries.CommutativeAlgebra.GeometricallyIntegral.Defs
public import SchemeTheory.Varieties.Smooth.GeometricallyReducedFibres
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The curve case of Stacks Tag 0FH7

Let `k` be a separably closed field and let `n` be an integer invertible in `k`. This file proves
the base case of the induction of Stacks Tag 0FH7: for every proper smooth geometrically
irreducible `k`-scheme `X` of dimension one and every pair `x, x'` of `k`-rational points of `X`,
the class `[x] - [x']` is `n` times a class of `CH_0(X)`. That is
`DCAG.WeilCohomology.RationalPointDifferenceDivisible k n 1`, exactly what
`DCAG.WeilCohomology.rationalPointDifferenceDivisible_of_dimOne` asks for as its hypothesis
`hcurve`.

The argument is the source's. The class `[x] - [x']` is the image under
`AlgebraicGeometry.curvePicardToChowZero` of the degree-zero Picard class of
`𝒪_X(x) ⊗ 𝒪_X(x')^{-1}`, which is
`AlgebraicGeometry.exists_curvePicardToChowZero_eq_rationalPointChowClass_sub`. The degree-zero
Picard group is the group of `k`-rational points of the Jacobian, an abelian variety, and a
`k`-rational point of an abelian variety over a separably closed field is `[n]` of a `k`-rational
point, which is `DCAG.Groupoids.exists_comp_zpow_id_left_eq_of_isSepClosed`. Applying the
homomorphism `Pic(X) ⟶ CH_0(X)` to the resulting equation finishes.

## Main results

* `DCAG.Curves.smoothOfRelativeDimension_one_of_topologicalKrullDim_eq_one` — a smooth
  geometrically irreducible `k`-scheme of topological dimension one is smooth of relative
  dimension one.
* `DCAG.WeilCohomology.curveHasOneDimensionalSections` — a proper smooth geometrically
  irreducible `k`-scheme has `dim_k H^0(X, 𝒪_X) = 1`, from clause (7) of Stacks Tag 0BUG.

`DCAG.Curves.smoothOfRelativeDimension_one_of_topologicalKrullDim_eq_one` and
`DCAG.WeilCohomology.curveHasOneDimensionalSections` are the two halves of the passage from the
description of a curve by smoothness and dimension one to the description the Picard machinery of
this library is stated for; the section below on that passage says how each is proved. Neither is
a hypothesis of anything any more.

## The carried hypotheses, what each asserts, and where each is consumed

Two hypotheses are carried beyond those of Stacks Tag 0FH7. Neither is proved in this
library; each is consumed exactly once in
`DCAG.WeilCohomology.rationalPointDifferenceDivisible_one`.

### `HasJacobianParametrizations k n`: the Jacobian as a variety

This is the content of Stacks Tag 0BA0, that the degree-zero Picard group `Pic⁰(X)` of a smooth
proper curve is the group of `k`-points of an abelian variety. **No declaration of that tag exists
in any build target of this repository** — searching by conclusion shape rather than by name, there
is no equivalence, isomorphism or bijection anywhere in `StacksCore/` or
`StacksFrontier/AlgebraicGeometry/` between a Picard group and a type of sections of a group scheme,
and no `CategoryTheory.GrpObj` or `AlgebraicGeometry.IsAbelianVariety` instance whose subject is
built from a Picard functor or Picard scheme. The only representability machinery present,
`AlgebraicGeometry.exists_grp_iso_of_representable_openSubfunctor`, is a criterion for an abstract
group-valued functor that nothing in the repository imports, let alone applies to the Picard
functor.

It is stated at the weakest form the proof below actually uses, which is considerably weaker than
Tag 0BA0:

* the map `φ` from `k`-points of `A` to `Pic(X)` is an arbitrary function, not a group
  homomorphism, and no injectivity is asked of it — so this is not an isomorphism
  `Pic⁰(X) ≅ A(k)`, only a parametrization;
* `φ` is required to hit the degree-zero classes only, not all of `Pic(X)`;
* the group law of `A` enters only through one identity, `φ (g' ∘ [n]) = n • φ g'`, and only at
  the integer `n` in question and only for `g, g'` that are sections of the structure morphism;
* the abelian variety is not asked to be the Jacobian, to have dimension the genus, or to be
  related to `X` in any other way.

It is consumed to produce the abelian variety, the point `g` above the degree-zero class, and the
equation that turns the group-side divisibility into divisibility in `Pic(X)`.

`DCAG.WeilCohomology.jacobianParametrization_of_degreeZero_trivial` discharges it on a curve
whose degree-zero Picard group is trivial, taking `A` to be the trivial group scheme — shown to be
an abelian variety by `DCAG.WeilCohomology.isAbelianVariety_grpTrivial` — and `φ` the zero map.
So the hypothesis has a model and is not vacuous.

### `DCAG.Groupoids.EtaleZPowIdOfIsUnit`: the étale clause of Stacks Tag 03RP

Multiplication by an integer invertible in `k` is étale on an abelian variety. This is already
disclosed upstream, at `DCAG.Groupoids.EtaleZPowIdOfIsUnit`, and is carried here in exactly that
form rather than re-disclosed: it is the hypothesis `h03RP`, quantified over the abelian varieties
the Jacobian input produces, and it is handed straight to
`DCAG.Groupoids.exists_comp_zpow_id_left_eq_of_isSepClosed`, which is where it is spent. The
reason it is open there — that
`DCAG.Groupoids.etale_zpow_id_iff_isUnit_intCast_iff_forall_two_le` is a self-reduction carrying
its own conclusion for `n ≥ 2`, and
`DCAG.Groupoids.etale_zpow_id_iff_isUnit_intCast_of_natAbs_le_one` settles only
`d ∈ {0, 1, -1}` — is recorded at its own declaration.

## The passage to the Picard machinery's description of a curve, both halves proved

`DCAG.WeilCohomology.RationalPointDifferenceDivisible` describes its curve as proper, smooth and
geometrically irreducible over `k` with `topologicalKrullDim X = 1`. The Picard and degree
machinery of this library — `AlgebraicGeometry.invertibleCurveDegreeHom`,
`AlgebraicGeometry.curvePicardToChowZero` and
`AlgebraicGeometry.exists_curvePicardToChowZero_eq_rationalPointChowClass_sub` — instead describes
its curve by `AlgebraicGeometry.SmoothOfRelativeDimension 1 f` and by
`Module.finrank k (AlgebraicGeometry.structureSheafCohomology f 0) = 1`. The two descriptions agree
mathematically, and both halves of the passage are now proved here, so neither costs a hypothesis.
Each is used once, to build the instance and to supply the hypothesis that the Chow/Picard
identification demands.

* The relative dimension is **proved** by
  `DCAG.Curves.smoothOfRelativeDimension_one_of_topologicalKrullDim_eq_one`: a morphism smooth
  at `x` is standard smooth on a neighbourhood of `x`, Stacks Tag 01V9 (1) implies (5), and the
  relative dimension of that presentation is the fibre dimension at `x`, Stacks Tag 02G1; over a
  field the fibre at the only point of the base is `X` itself. The three facts that chain
  into it are named at that declaration.
* The sections statement is **proved** by
  `DCAG.WeilCohomology.curveHasOneDimensionalSections`, from clause (7) of Stacks Tag 0BUG as
  `DCAG.AlgebraicGeometry.ProperSectionsGeom.isIso_globalSections_of_isProper` has it: a proper,
  geometrically reduced, geometrically connected scheme over `k` has `k` for its ring of global
  functions. A smooth morphism is geometrically reduced
  (`AlgebraicGeometry.geometricallyReduced_of_smooth`, Stacks Tag 056T) and a geometrically
  irreducible one is geometrically connected, which supplies the two hypotheses of that clause;
  `AlgebraicGeometry.structureSheafCohomologyIsoCohomologyOverField` and
  `AlgebraicGeometry.finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections` turn the
  resulting ring isomorphism into the `k`-dimension statement. The dimension of `X` is not used.

Neither half is stated as a hypothesis-shaped `Prop` definition quantified over all curves, as
both were while they were hypotheses. Once the thing such a definition asserts is proved, its only
remaining role is to be the statement of its own proof, which is a wrapper; and the quantified
shape is narrower than what is proved, since it asks for properness, which the relative-dimension
half does not need, and for dimension one, which the sections half does not need. The two theorems
are stated at their own hypotheses instead.

## What is *not* assumed

Projectivity is not assumed, only properness, which is weaker than Stacks Tag 0FH7's hypothesis
and so makes the result stronger. Integrality of `X` is not assumed; the Picard results used
recover it from the sections condition through
`AlgebraicGeometry.GenusOne.isIntegral`. No genus hypothesis appears.

## Implementation notes

The abelian variety is carried as a bundled `CategoryTheory.Grp (Over (Spec (.of k)))` rather than
as an object of `Over (Spec (.of k))` together with a separate `CategoryTheory.GrpObj` field, so
that the group-object structure travels with it through the existential quantifier and the `zpow`
notation `(𝟙 A.X) ^ n` elaborates without a `letI`.

Multiplication by `n` is written as the source writes it, `(𝟙 A : A ⟶ A) ^ n` in the group
`A ⟶ A` of `CategoryTheory.MonObj`, and its action on a point is composition on the left. No group
structure is placed on the set of `k`-rational points: this library has none, and the one identity
the proof needs is stated directly in terms of that composition.

No `@[stacks]` attribute is attached anywhere in this file. In particular Stacks Tag 0FH7 is not
registered: the results below carry two hypotheses the tag does not, so a registration would
assert something that is not proved. Stacks Tag 0BA0 is not registered either, for the stronger
reason that nothing here proves any part of it. Stacks Tag 0BUG is not registered on
`DCAG.WeilCohomology.curveHasOneDimensionalSections` either: that declaration is a corollary of
the tag's clause (7) at narrower hypotheses — smooth and geometrically irreducible, over a field —
so the registration belongs where it already is, on
`DCAG.AlgebraicGeometry.ProperSectionsGeom.isIso_globalSections_of_isProper` for clause (7) and
on `AlgebraicGeometry.isIso_globalSections_of_geometricallyIntegral` for clause (8). Stacks Tags
01V9 and 02G1 are likewise left where they are rather than moved onto
`DCAG.Curves.smoothOfRelativeDimension_one_of_topologicalKrullDim_eq_one`, for the reason given
at that declaration.

## References

* [Stacks Project, Tag 01V9](https://stacks.math.columbia.edu/tag/01V9)
* [Stacks Project, Tag 02G1](https://stacks.math.columbia.edu/tag/02G1)
* [Stacks Project, Tag 03RP](https://stacks.math.columbia.edu/tag/03RP)
* [Stacks Project, Tag 056T](https://stacks.math.columbia.edu/tag/056T)
* [Stacks Project, Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0)
* [Stacks Project, Tag 0BUG](https://stacks.math.columbia.edu/tag/0BUG)
* [Stacks Project, Tag 0FH7](https://stacks.math.columbia.edu/tag/0FH7)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory DCAG.Chow
open scoped CategoryTheory.MonObj

universe u

namespace DCAG.Curves

/-! ### Relative dimension one from smoothness and dimension one -/

/-- **A smooth geometrically irreducible scheme of dimension one over a field is smooth of
relative dimension one.** This is the passage from the description of a curve by smoothness
together with `topologicalKrullDim X = 1` to the indexed class
`AlgebraicGeometry.SmoothOfRelativeDimension 1 f` that the Picard and degree machinery of this
library is stated for.

Geometric irreducibility over the one-point base `Spec k` makes `X` irreducible, hence
equidimensional, so `DCAG.Curves.relativeDimension_one_of_equidimensional` turns the dimension
of `X` into relative dimension one of `f` in the sense of Stacks Tag 02NJ, the unique fibre over
a field being `X` itself. `AlgebraicGeometry.topologicalKrullDimAt_fiber_eq_of_relativeDimension`,
applied at the whole of `X` as the open subscheme, reads that off as the fibre dimension at every
point of `X`, which is how Stacks Tag 02G1 describes the relative dimension of a smooth
morphism. Finally `DCAG.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq` upgrades a
smooth morphism with constant fibre dimension to one of that relative dimension, its own proof
going through the standard smooth presentation of Stacks Tag 01V9, clause (1) implies clause (5).

Properness is not needed, and geometric irreducibility is used only through equidimensionality
of `X`.

No Stacks tag is registered here: the statement is an application of Stacks Tags 01V9 and 02G1 at
dimension one over a field, not either tag's own statement, and both are already registered in
this library — 01V9 on `DCAG.Tag01V9NumericalCriterion.smoothAt_tfae` and 02G1 on
`AlgebraicGeometry.finrank_stalk_relativeDifferentials_eq_fiberDimensionAt`. -/
theorem smoothOfRelativeDimension_one_of_topologicalKrullDim_eq_one (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [Smooth f] [GeometricallyIrreducible f]
    (hdim : topologicalKrullDim X = ((1 : ℕ) : WithBot ℕ∞)) :
    SmoothOfRelativeDimension 1 f := by
  have : Subsingleton (Spec (CommRingCat.of k)) := by
    change Subsingleton (PrimeSpectrum k); infer_instance
  have : IrreducibleSpace X := GeometricallyIrreducible.irreducibleSpace_of_subsingleton f
  have hrel : RelativeDimension f 1 :=
    relativeDimension_one_of_equidimensional k f
      (TopologicalSpace.Equidimensional.of_preirreducibleSpace X) (by rw [hdim]; norm_num)
  refine DCAG.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq f 1 fun x => ?_
  exact topologicalKrullDimAt_fiber_eq_of_relativeDimension f ⊤ 1
    (RelativeDimension.comp_isOpenImmersion (⊤ : X.Opens).ι f hrel) x trivial

end DCAG.Curves

namespace DCAG.WeilCohomology

/-! ### The sections of a proper smooth geometrically irreducible scheme -/

/-- **The global functions on a proper smooth geometrically irreducible `k`-scheme are the
constants.** This is the second half of the passage from the description of a curve used by
`DCAG.WeilCohomology.RationalPointDifferenceDivisible` to the one used by the Picard machinery of
this library, where it is the hypothesis called `h0`.

This is clause (7) of Stacks Tag 0BUG,
`DCAG.AlgebraicGeometry.ProperSectionsGeom.isIso_globalSections_of_isProper`, at the two
hypotheses the smooth geometrically irreducible case supplies: geometric reducedness is
`AlgebraicGeometry.geometricallyReduced_of_smooth` (Stacks Tag 056T), and geometric connectedness
follows from geometric irreducibility because every base change of `f` to a field then has an
irreducible, hence connected, underlying space. That clause gives the ring statement, that
`k ⟶ Γ(X, 𝒪_X)` is an isomorphism; the `k`-dimension statement is read off it through
`AlgebraicGeometry.structureSheafCohomologyIsoCohomologyOverField` in degree zero and
`AlgebraicGeometry.finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections`.

No dimension hypothesis appears: `dim_k H^0(X, 𝒪_X) = 1` holds in every dimension, so the
statement is left at the hypotheses its proof uses rather than at the dimension-one shape
`DCAG.WeilCohomology.RationalPointDifferenceDivisible` hands on. -/
@[sga "1 IX 6.1" "special case", sga "7 X 1.13" "H^0(Y,O_Y)=k"]
theorem curveHasOneDimensionalSections (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] [Smooth f] [GeometricallyIrreducible f] :
    Module.finrank k (structureSheafCohomology f 0) = 1 := by
  have : GeometricallyReduced f := geometricallyReduced_of_smooth f
  have : GeometricallyConnected f := by
    rw [GeometricallyConnected.eq_geometrically]
    intro K _ y Z fst snd hpull
    have : IrreducibleSpace Z :=
      GeometricallyIrreducible.geometrically_irreducibleSpace y fst snd hpull
    infer_instance
  have hiso : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) :=
    DCAG.AlgebraicGeometry.ProperSectionsGeom.isIso_globalSections_of_isProper k f
  let : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
  have hbij : Function.Bijective (algebraMap k Γ(X, ⊤)) := by
    rw [RingHom.algebraMap_toAlgebra]
    exact ConcreteCategory.bijective_of_isIso _
  rw [(structureSheafCohomologyIsoCohomologyOverField k f 0).toLinearEquiv.finrank_eq,
    finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections k f,
    ← (AlgEquiv.ofBijective (Algebra.ofId k Γ(X, ⊤)) hbij).toLinearEquiv.finrank_eq,
    Module.finrank_self]

end DCAG.WeilCohomology

end
