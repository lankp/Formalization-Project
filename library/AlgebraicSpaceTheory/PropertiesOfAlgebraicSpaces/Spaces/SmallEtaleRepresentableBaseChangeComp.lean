/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleRepresentableBaseChangeComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AssociatedModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartCorrespondenceComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeChartUnit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardChartComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapChart
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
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
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleTwoIsoAtlasReduction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange

/-!
# Chart base change of a representable algebraic space is compatible with composition

`AlgebraicGeometry.Space.representedSmallEtaleBaseChangeIso` identifies, for a morphism
`g : T' ⟶ T` of the big fppf category over `S`, base change of étale scheme charts along the
represented morphism of algebraic spaces with base change of schemes along `g`, across the
identification `AlgebraicGeometry.Space.representedSmallEtaleEquivalence` of the small étale site
of `yoneda.obj U` with the small étale site of the scheme underlying `U`.  This file proves that
those identifications paste: for `h : T'' ⟶ T'` and `g : T' ⟶ T`, pasting the square of `h`
against the square of `g` and contracting the two base changes on each side gives the square of
`h ≫ g`.

Both sides are morphisms into a chosen fibre product of schemes, so the equality is checked on
the two cartesian projections.  The projection to `T''` is automatic, both sides being morphisms
over `T''`; the projection to the chart is the triangle of cartesian projections
`AlgebraicGeometry.Space.toOver_map_chartBaseChangeCompComparison_comp_snd`, read through the
two representability squares.

## Main definitions

* `AlgebraicGeometry.Space.smallBaseChangeChartFactoredCompIso` is
  `AlgebraicGeometry.Space.smallBaseChangeChartCompIso` at a chosen factorisation `h ≫ g = k` of
  the composite, which is what is needed when the composite arrow is presented by a term that is
  only provably, not syntactically, equal to `h ≫ g`.

## Main results

* `AlgebraicGeometry.Space.representedSpaceMap_comp`: the morphisms of algebraic spaces
  represented by a composite compose.

## Implementation notes

The morphism of algebraic spaces represented by `h ≫ g` is only *provably* the composite of the
morphisms represented by `h` and by `g` — `yoneda.map (h ≫ g)` and
`yoneda.map h ≫ yoneda.map g` are not syntactically equal — so the base-changed chart below the
composite cannot be compared with the iterated base-changed chart by the existing
`AlgebraicGeometry.Space.smallBaseChangeChartCompIso`, whose composite is the literal `h ≫ g`.
Each statement about the composite is therefore proved in the factored form, at a variable `k`
with `hk : h ≫ g = k`, by `subst hk`; the representability witness is a proposition, so after
the substitution the witness supplied for `k` is the one the unfactored statement quantifies
over and no transport remains.  This is the idiom of
`AlgebraicGeometry.smallEtaleBaseChange_factoredCompIso`.

The proof of the chart identity is written as explicit applications of `Eq.trans` and
`congrArg` rather than with `rw` or `simp`: the base-changed chart has two definitionally equal
spellings — as an object of the small étale site of the scheme underlying `T''` and as the chosen
fibre product of schemes — and the syntactic matching of `rw` and of `simp`'s discrimination tree
does not see through them, while the unifier of `refine` does.

No tag is registered.  Stacks 03G2, part (4) is tagged on the base change of charts
`AlgebraicGeometry.Space.smallBaseChange` itself, and
`AlgebraicGeometry.Space.representedSmallEtaleBaseChangeIso` carries no tag either; what is
added here is that this identification is functorial in the morphism.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
* [Stacks Project, Tag 021J](https://stacks.math.columbia.edu/tag/021J)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

attribute [local instance] AlgebraicGeometry.Space.isContinuous_smallBaseChange

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The composition law of the two base changes -/

section RepComp

variable {T'' T' T : BigFppfOver B S hS} (h : T'' ⟶ T') (g : T' ⟶ T)
  (hh : yoneda.relativelyRepresentable (yoneda.map h))
  (hg : yoneda.relativelyRepresentable (yoneda.map g))
  (hhg : yoneda.relativelyRepresentable (yoneda.map (h ≫ g)))

/-- **The morphisms of representable algebraic spaces represented by a composite compose.**
`AlgebraicGeometry.Space.representedSpaceMap` is the Yoneda image, and `yoneda` is a functor. -/
theorem representedSpaceMap_comp :
    representedSpaceMap B S hS h ≫ representedSpaceMap B S hS g =
      representedSpaceMap B S hS (h ≫ g) :=
  ObjectProperty.hom_ext _ (yoneda.map_comp h g).symm

end RepComp

end AlgebraicGeometry.Space

end
