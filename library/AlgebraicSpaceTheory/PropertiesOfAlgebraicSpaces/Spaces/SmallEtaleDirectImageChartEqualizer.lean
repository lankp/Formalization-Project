/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDirectImageChartEqualizer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleGlobalSectionsFork
public import Preliminaries.Tags.StacksAttribute

/-!
# The direct image on the small étale sites, on sections over a chart, as an equalizer

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` contained in a big fppf
site `B`, and let `P` be a sheaf of sets on the small étale site of `X`.  Let `V` be an étale
scheme chart of `Y`.  This file presents the sections of the direct image
`f_{small,*}P` over `V` as an equalizer of sections of `P` itself (Tag 03H7, Remark 66.18.4):
for a scheme `W` étale and surjective over `X ×_Y V` and a scheme `W'` presenting
`W ×_{X ×_Y V} W`, with projections `a, b : W' ⟶ W`,

`(f_{small,*}P)(V) ≃ {y : P(W) // a^*y = b^*y}`.

The sections of `f_{small,*}P` over `V` are the sections over `X ×_Y V` of the sheaf `P'` on the
spaces-étale site of `X` that restricts to `P` (Stacks 03G1, 03G2), and the presentation
isomorphism identifies the sections of `P'` over a chart with those of `P`.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleDirectImagePresentationIso`: the presentation
  isomorphism — the identification of the restriction to the scheme charts of the spaces-étale
  sheaf produced by the quasi-inverse of Stacks 03G1 with the original small étale sheaf, the
  counit of that equivalence.
* `AlgebraicGeometry.Space.smallEtaleDirectImageChartEqualizerEquiv`: the equalizer
  presentation itself, as a bijection, given a chart `W` covering `X ×_Y V` and a chart `W'`
  presenting the self-fibre product of `W` over it.

## Main results

* `AlgebraicGeometry.Space.exists_smallEtaleDirectImageChartEqualizerEquiv`: **Tag 03H7 for the
  small étale direct image.**  For every sheaf and every chart of the target, charts `W`, `W'`
  of the source and the bijection exist.

## References

* [Stacks Project, Tag 03H7](https://stacks.math.columbia.edu/tag/03H7)
* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 075M](https://stacks.math.columbia.edu/tag/075M)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v₁ u₁ v u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-! ### The presentation isomorphism -/

/-- **The presentation isomorphism of a sheaf on the small étale site.**  The quasi-inverse of
the comparison equivalence of Stacks 03G1 produces, from a sheaf `P` on the small étale site of
`X`, a sheaf on the spaces-étale site of `X`; this is the identification of the restriction of
that sheaf to the scheme charts with `P` itself: the counit of the equivalence, read on
underlying presheaves. -/
noncomputable def smallEtaleDirectImagePresentationIso
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) :
    (comparisonFunctor B S hS X).op ⋙
        ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj P).obj ≅ P.obj :=
  (sheafToPresheaf (SmallEtale.topology B S hS X.1) (Type u)).mapIso
    ((smallEtaleComparisonRestriction B S hS X).asEquivalence.counitIso.app P)

/-! ### The equalizer presentation at a chart -/

/-- The commutation of the two arrows of the equalizer diagram of Tag 03H7: when `W'` is the
self-fibre product of `g`, restricting along `g` and then along `a` is restricting along `g` and
then along `b`. -/
theorem smallEtaleDirectImageChartEqualizer_fork_comm
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    {U : SpacesEtale B S hS X} {W W' : SmallEtale B S hS X.1} {a b : W' ⟶ W}
    {g : (comparisonFunctor B S hS X).obj W ⟶ U}
    (hpb : IsPullback ((comparisonFunctor B S hS X).map a)
      ((comparisonFunctor B S hS X).map b) g g) :
    ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj P).obj.map g.op ≫
        ((comparisonFunctor B S hS X).op ⋙
          ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj P).obj).map a.op =
      ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj P).obj.map g.op ≫
        ((comparisonFunctor B S hS X).op ⋙
          ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj P).obj).map
            b.op := by
  change ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj P).obj.map g.op ≫
        ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj P).obj.map
          ((comparisonFunctor B S hS X).map a).op =
      ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj P).obj.map g.op ≫
        ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj P).obj.map
          ((comparisonFunctor B S hS X).map b).op
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, hpb.w]

/-- **The equalizer presentation of the sections of the direct image over a chart.**  Let `V`
be an étale scheme chart of `Y`, let `W` be an étale scheme chart of `X` whose comparison image
covers `X ×_Y V` through `g`, and let `W'` be an étale scheme chart of `X` presenting the
self-fibre product of `g`.  Then the sections of `f_{small,*}P` over `V` are in bijection with
the sections of `P` over `W` on which restriction along `a` and along `b` agree. -/
noncomputable def smallEtaleDirectImageChartEqualizerEquiv (f : X ⟶ Y)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) (V : SmallEtale B S hS Y.1)
    {W W' : SmallEtale B S hS X.1} {a b : W' ⟶ W}
    {g : (comparisonFunctor B S hS X).obj W ⟶ chartBaseChange B S hS f V}
    (hg : SpacesEtale.IsCovering B S hS X
      ⟨chartBaseChange B S hS f V, PreZeroHypercover.singleton.{u + 1} g⟩)
    (hpb : IsPullback ((comparisonFunctor B S hS X).map a)
      ((comparisonFunctor B S hS X).map b) g g) :
    ((smallEtaleDirectImage B S hS f).obj P).obj.obj (op V) ≃
      {y : P.obj.obj (op W) // P.obj.map a.op y = P.obj.map b.op y} :=
  (Fork.IsLimit.ptEquivSubtype (isLimitForkOfEtaleChartCovering B S hS X
      ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj P).obj
      ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj P).property hg hpb
      (smallEtaleDirectImageChartEqualizer_fork_comm B S hS P hpb))).trans
    (Functor.equalizerSubtypeEquivOfIso
      (smallEtaleDirectImagePresentationIso B S hS P) a.op b.op)

/-- **The equalizer presentation of the sections of the direct image over a chart, from a
covering chart of the base change.**  Given an étale scheme chart `W` of `X` whose comparison
image covers `X ×_Y V` through `g`, there are an étale scheme chart `W'` of `X` and morphisms
`a, b : W' ⟶ W` such that the sections of `f_{small,*}P` over `V` are in bijection with the
sections of `P` over `W` on which restriction along `a` and along `b` agree. -/
theorem exists_smallEtaleDirectImageChartEqualizerEquiv_of_presentation (f : X ⟶ Y)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) (V : SmallEtale B S hS Y.1)
    {W : SmallEtale B S hS X.1}
    (g : (comparisonFunctor B S hS X).obj W ⟶ chartBaseChange B S hS f V)
    (hg : SpacesEtale.IsCovering B S hS X
      ⟨chartBaseChange B S hS f V, PreZeroHypercover.singleton.{u + 1} g⟩) :
    ∃ (W' : SmallEtale B S hS X.1) (a b : W' ⟶ W),
      Nonempty (((smallEtaleDirectImage B S hS f).obj P).obj.obj (op V) ≃
        {y : P.obj.obj (op W) // P.obj.map a.op y = P.obj.map b.op y}) := by
  obtain ⟨W', a, b, hpb⟩ :=
    exists_etaleChart_isPullback_self B S hS X (chartBaseChange B S hS f V) W g
  exact ⟨W', a, b, ⟨smallEtaleDirectImageChartEqualizerEquiv B S hS f P V hg hpb⟩⟩

/-- **Tag 03H7 for the direct image on the small étale sites.**  Let `f : X ⟶ Y` be a morphism
of algebraic spaces, let `P` be a sheaf of sets on the small étale site of `X`, and let `V` be
an étale scheme chart of `Y`.  Then there are étale scheme charts `W`, `W'` of `X` and two
morphisms `a, b : W' ⟶ W` such that

`(f_{small,*}P)(V) ⟶ P(W) ⇉ P(W')`

is an equalizer: the sections of the direct image over `V` are in bijection with the sections of
`P` over `W` on which restriction along `a` and restriction along `b` agree. -/
@[stacks 03H7 "the equalizer diagram, for the direct image on the small etale sites: the \
sections of f_{small,*}P over an etale scheme chart V of Y are the equalizer of the sections \
of P over an etale scheme chart W covering X x_Y V and over a chart W' presenting the \
self-fibre product of W over X x_Y V"]
theorem exists_smallEtaleDirectImageChartEqualizerEquiv (f : X ⟶ Y)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) (V : SmallEtale B S hS Y.1) :
    ∃ (W W' : SmallEtale B S hS X.1) (a b : W' ⟶ W),
      Nonempty (((smallEtaleDirectImage B S hS f).obj P).obj.obj (op V) ≃
        {y : P.obj.obj (op W) // P.obj.map a.op y = P.obj.map b.op y}) := by
  obtain ⟨W, g, -, -, hg⟩ :=
    exists_etaleChart_singleton_covering B S hS X (chartBaseChange B S hS f V)
  exact ⟨W, exists_smallEtaleDirectImageChartEqualizerEquiv_of_presentation B S hS f P V g hg⟩

end AlgebraicGeometry.Space

end
