/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleChartModuleGlueing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSheaves
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCompIsoAssoc

/-!
# Chartwise glueing data for modules on an algebraic space

Stacks 03LY describes a sheaf of `𝒪_X`-modules on the small étale site of an algebraic space `X`
by the following data: a sheaf `F_U` of `𝒪_U`-modules on the small étale site of every étale
scheme chart `U` of `X`, and an isomorphism `c_f : f^*F_U ≅ F_V` for every morphism `f : V ⟶ U`
of charts, where `f^*` is the pullback of modules of Stacks 03LU along the represented morphism
of algebraic spaces, subject to the cocycle condition `c_g ∘ g^*c_f = c_{g ≫ f}`.  This file
supplies those data: the chartwise pullbacks, the canonical comparisons through which the cocycle
condition is stated, and the category they assemble into.

Every morphism of the small étale site of `X` represents an étale morphism of algebraic spaces
(`AlgebraicGeometry.Space.isEtale_chartMap`), so by Stacks 03LV the chartwise pullbacks are the
exact, tensor-free ones; they are nonetheless taken here to be
`AlgebraicGeometry.Space.modulePullback`, the pullback of Stacks 03LU itself, which is the
functor the source's `f_{small}^*` names and the one whose composition comparison the cocycle
condition is stated through.

## Main definitions

* `AlgebraicGeometry.Space.chartModuleRestriction` is the restriction of an `𝒪_X`-module to an
  étale scheme chart, and `AlgebraicGeometry.Space.chartModuleInverseImage` the chartwise
  pullback of modules along a morphism of charts.

## Main results

* `AlgebraicGeometry.Space.chartModuleRestrictionComp`: restriction of a module to a chart
  followed by the chartwise pullback along a morphism of charts is restriction to the smaller
  chart.

## Implementation notes

Both comparisons are the composition comparison
`AlgebraicGeometry.Space.modulePullbackCompIso` of Stacks 03LU, transported along an *equality*
of morphisms of algebraic spaces — `AlgebraicGeometry.Space.chartMap_comp` and
`AlgebraicGeometry.Space.chartMap_comp_chartToSpace` — so the `CategoryTheory.eqToIso` in each
proof is unavoidable: the two composites of chart morphisms are equal, not merely isomorphic,
while the composition comparison is stated about the composite morphism.

The cocycle condition is a named predicate, `AlgebraicGeometry.Space.IsChartModuleCocycle`,
rather than an equation written out in the field of the structure.  Written out, it is accepted
by the elaborator but the kernel does not finish checking the resulting inductive declaration,
because the equation mentions the comparison at three charts at once.  Naming the condition keeps
the equation out of the inductive declaration, where it is checked once as the body of a
definition instead of repeatedly in the generated constructor and projections.

### Why the comparison is applied by a definition of its own

What makes a cocycle condition *indexed by objects* reachable at these concrete comparisons is
`AlgebraicGeometry.Space.chartModuleInverseImageCompApp`, through which
`AlgebraicGeometry.Space.IsChartModuleCocycle` applies
`AlgebraicGeometry.Space.chartModuleInverseImageComp` to `F_U`.  It is the same morphism as the
component of that comparison; what it changes is the spelling of its source, from the value
`(f^* ⋙ g^*).obj F_U` of a composite functor to the iterated pullback `g^*(f^*F_U)`.

The reason this matters, and the reason an earlier pass recorded the obstruction here as
unreachable, is a reduction that does not terminate.  Deciding
`(f^* ⋙ g^*).obj M = g^*(f^*M)` is cheap when `M` is given: `CategoryTheory.Functor.comp` is
unfolded once and the two sides match.  It is *not* cheap when the two sides are additionally
asked to reconcile two spellings of `M` — and that is exactly the situation at a glueing datum,
whose `sheaf` field is a function, so that `sheaf U` is a redex and not the term the cocycle was
proved about.  Then the reduction cannot match early, and `AlgebraicGeometry.Space.modulePullback`
is unfolded without bound.  Nothing about `AlgebraicGeometry.Space.chartSpace` or the comparison
equivalence of Stacks 03G1 is involved: every *individual* object-level and morphism-level
identity between the two spellings, including `HEq` of the comparison components, is checked by
`rfl` in a fraction of a second.  It is only their reconciliation inside one unification problem
that diverges.

So the passage from the functor-level coherence to the glueing datum is made in three steps, each
of which leaves nothing to reconcile:

* `CategoryTheory.Functor.cocycle_app_of_iso_of_eq` turns the functor-level coherence
  `AlgebraicGeometry.Space.chartModuleRestrictionComp_cocycle` into the identity at one module,
  with all four morphisms supplied positionally between the uncomposed objects.  On the variable
  functors of that lemma the composed and uncomposed spellings agree by one projection;
* `AlgebraicGeometry.Space.chartModuleRestrictionTransitions_cocycle` is that identity at the
  restriction family, in the spelling `(f^*(F|_U), F|_V, F|_W)`;
* `CategoryTheory.Functor.map_comp_eq_comp_of_heq` transports it to the spelling the predicate's
  instantiation produces, one object and one morphism at a time.

For the same reason `AlgebraicGeometry.Space.chartModuleRestrictionTransitions` lists the four
components of `AlgebraicGeometry.Space.chartModuleRestrictionComp` at `F` one by one instead of
handing the comparison over whole: its `hom` is then reached by a single projection rather than by
reducing `CategoryTheory.Iso.app` of a composite comparison.  And
`AlgebraicGeometry.Space.canonicalChartModuleGlueingData` is assembled from three named
declarations whose types are *syntactically* the three fields of the structure, so that the kernel
has no defeq to decide at the constructor at all.

## Where the equivalence of Stacks 03LY is proved

Not proved here is the equivalence of Stacks 03LY itself, between `𝒪_X`-modules and
`AlgebraicGeometry.Space.ChartModuleGlueingData`; what is proved here is the functor
`AlgebraicGeometry.Space.chartModuleGlueingFunctor` between them.  That functor *is* an
equivalence, and that is
`AlgebraicGeometry.Space.chartModuleGlueingEquivalence` together with
`AlgebraicGeometry.Space.chartModuleGlueingFunctor_isEquivalence`, in
`StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleChartModuleGlueingEquivalence.lean`.  The rest of
this section describes the route taken there, and is a record of how the pieces fit rather than a
list of what is owed.

The remaining content is that this functor is fully faithful and essentially surjective, which the
source deduces from Stacks 03LV and Stacks 03LS.  The transport that gives it is: compose
`CategoryTheory.SiteGlueing.canonicalModuleEquivalence` — the glueing equivalence for sheaves of
modules on an arbitrary site, in
`StacksFrontier/CategoryTheory/Sites/Glueing/AbsoluteGlueingAnySite.lean` — with an equivalence
between the slice-indexed glueing data of that file and the chart-indexed data of this one.  Both
are indexed by the objects of the small étale site of `X`; they differ only in the fibre over a
chart `U`, which is `SheafOfModules` over `(AlgebraicGeometry.Space.structureRingSheaf X).over U`
on one side and `AlgebraicGeometry.Space.Modules` at `AlgebraicGeometry.Space.chartSpace` on the
other, and in the pullback along a morphism of charts.  The object-by-object dictionary between
the two is
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/ChartModuleSliceComparison.lean`:
`AlgebraicGeometry.Space.chartModuleRestrictionSliceIso` and
`AlgebraicGeometry.Space.chartModuleInverseImageSliceIso`.

The dictionary is *fibrewise an equivalence*:
`AlgebraicGeometry.Space.isEquivalence_chartModuleSliceReindex`, in the same file, which is
`SheafOfModules.pushforwardPushforwardEquivalence` at the comparison equivalence of Stacks 04M0.

What the transport needs next, and what is not supplied here, is the *coherence* of that
dictionary with the composition comparisons: that
`AlgebraicGeometry.Space.chartModuleInverseImageSliceIso` carries
`AlgebraicGeometry.Space.chartModuleInverseImageComp` to
`CategoryTheory.SiteGlueing.overMapComp`, and that
`AlgebraicGeometry.Space.chartModuleRestrictionSliceIso` carries
`AlgebraicGeometry.Space.chartModuleRestrictionComp` to the slice-side comparison.  These are the
two squares a functor between the two categories of glueing data must have in order to carry one
cocycle condition to the other, and they are proved in
`StacksFrontier/AlgebraicGeometry/Spaces/ChartModuleSliceCoherence.lean` and
`StacksFrontier/AlgebraicGeometry/Spaces/ChartModuleRestrictionSliceCoherence.lean`.

Both squares reduce to one statement, and it is the module analogue of the *bridge* that the
corresponding development for sheaves of sets needs.  The slice side of each square is
`SheafOfModules.pushforwardComp`, which on sections is a restriction map and nothing else —
`CategoryTheory.SiteGlueing.overMapComp_hom_app_val_app` is `rfl`.  The chart side is not: both
`AlgebraicGeometry.Space.chartModuleInverseImageComp` and
`AlgebraicGeometry.Space.chartModuleRestrictionComp` are
`AlgebraicGeometry.Space.modulePullbackCompIso` of Stacks 03LU, an adjoint mate, while the
dictionary passes to sections through
`AlgebraicGeometry.Space.modulePullbackIsoEtaleModulePullback` of Stacks Equation 03LW, also an
adjoint mate.  So what the two squares rest on is their compatibility: that for étale morphisms
`k` and `l` of algebraic spaces, the comparison of Stacks 03LW at `k`, then at `l`, agrees with
the comparison at `k ≫ l` through `AlgebraicGeometry.Space.modulePullbackCompIso` on one side and
through the *strict* composition of the étale restrictions on the other —

`modulePullbackCompIso k l ≪≫ (03LW at k ≫ l)`
  `= whiskerRight (03LW at l) _ ≪≫ whiskerLeft _ (03LW at k)`

modulo the identification of the two composite étale restrictions, which is an equality of
functors because `AlgebraicGeometry.Space.smallEtalePostcomp` composes strictly.

That is `AlgebraicGeometry.Space.modulePullbackCompIso_hom_comp_etaleRestriction` in
`PropertiesOfAlgebraicSpaces/Spaces/SmallEtaleModulePullbackCompIsoEtaleRestriction.lean`,
whose
one hypothesis is that the two adjunctions of étale restriction along the composite — the one
assembled from the two factors through
`AlgebraicGeometry.Space.modulePushforwardCompIso`, which is
`AlgebraicGeometry.Space.etaleModulePullbackCompAdjunction`, and
`AlgebraicGeometry.Space.etaleModulePullbackAdjunction` at the composite — have the same unit.
That hypothesis is proved for any composable pair of étale morphisms, with no representability,
by `AlgebraicGeometry.Space.etaleModulePullbackCompAdjunction_unit` in
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/EtaleModuleUnitCompJoin.lean`.  The
route through the chart
projection, whose ingredients are in
`StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModulePullbackCompUnitEq.lean`, reached it only
at
a representable morphism: both units are morphisms into the direct image along the composite,
hence determined by their chart projections, and both chart projections are restriction of
sections along the
cartesian projection.  Representability is no restriction for Stacks 03LY, where the squares are
needed only at `AlgebraicGeometry.Space.chartMap` and
`AlgebraicGeometry.Space.chartToSpace`, both relatively representable
(`AlgebraicGeometry.Space.relativelyRepresentable_chartMap`,
`AlgebraicGeometry.Space.relativelyRepresentable_chartToSpace`); so
`StacksFrontier/AlgebraicGeometry/Spaces/ChartModuleSliceDictionarySquares.lean` discharges the
hypothesis and states both squares unconditionally.

On that the four-step assembly that the corresponding statement for sheaves of sets performs in
`StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleChartGlueingEquivalence.lean` goes through for
modules, in
`StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleChartModuleGlueingEquivalence.lean`: the
chartwise
reading of a slice-indexed datum, its faithfulness and fullness from the fibrewise equivalence
`AlgebraicGeometry.Space.isEquivalence_chartModuleSliceReindex`, its essential surjectivity from
a quasi-inverse datum, and the identification of
`AlgebraicGeometry.Space.chartModuleGlueingFunctor` with
`CategoryTheory.SiteGlueing.canonicalModuleFunctor` read chartwise.

## References

* [Stacks Project, Tag 03LY](https://stacks.math.columbia.edu/tag/03LY)
* [Stacks Project, Tag 03LS](https://stacks.math.columbia.edu/tag/03LS)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
* [Stacks Project, Tag 0GWK](https://stacks.math.columbia.edu/tag/0GWK)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LV](https://stacks.math.columbia.edu/tag/03LV)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-! ### The chartwise pullbacks of modules -/

/-- **Stacks 03LY.** The pullback of `𝒪`-modules of Stacks 03LU along the morphism of algebraic
spaces represented by a morphism of étale scheme charts of `X`.  This is the functor
`f_{small}^*` in which the source states the transition isomorphisms. -/
@[stacks 03LY "the chartwise pullback of modules"]
noncomputable def chartModuleInverseImage {V U : SmallEtale B S hS X.1} (f : V ⟶ U) :
    Modules.{u, u} B S hS (chartSpace B S hS X U).1 (chartSpace B S hS X U).2 ⥤
      Modules.{u, u} B S hS (chartSpace B S hS X V).1 (chartSpace B S hS X V).2 :=
  modulePullback B S hS (chartMap B S hS X f)

/-- Restriction of an `𝒪_X`-module to an étale scheme chart, by pullback of modules along the
structure morphism of the chart. -/
noncomputable def chartModuleRestriction (U : SmallEtale B S hS X.1) :
    Modules.{u, u} B S hS X.1 X.2 ⥤
      Modules.{u, u} B S hS (chartSpace B S hS X U).1 (chartSpace B S hS X U).2 :=
  modulePullback B S hS (chartToSpace B S hS X U)

/-- **Stacks 03LY.** Restriction of a module to a chart commutes canonically with further
chartwise pullback along a morphism of charts: the composite of the structure morphism of the
larger chart with the morphism of charts is the structure morphism of the smaller chart. -/
@[stacks 03LY "compatibility of chart restriction with the chartwise pullback"]
noncomputable def chartModuleRestrictionComp {V U : SmallEtale B S hS X.1} (f : V ⟶ U) :
    chartModuleRestriction B S hS X U ⋙ chartModuleInverseImage B S hS X f ≅
      chartModuleRestriction B S hS X V :=
  modulePullbackCompIso B S hS (chartMap B S hS X f) (chartToSpace B S hS X U) ≪≫
    eqToIso (congrArg (fun k ↦ modulePullback B S hS k)
      (chartMap_comp_chartToSpace B S hS X f))

end AlgebraicGeometry.Space

end
