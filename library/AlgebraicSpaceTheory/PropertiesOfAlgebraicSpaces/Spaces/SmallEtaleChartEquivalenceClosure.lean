/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleChartEquivalenceClosure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSheaves
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.Over
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRestrictionInverseImage
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Restriction to the charts is restriction to the slices

Stacks 03LS describes a sheaf on the small étale site of an algebraic space `X` by its
restrictions to the étale scheme charts of `X` together with the comparison isomorphisms between
successive restrictions, and asserts that the description is an equivalence of categories.
`StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleChartGlueing` supplies the two ends of that
assertion — the glueing equivalence of Stacks 0GWK at the small étale site, whose data are
indexed by the *slices* `X_étale/U`, and the category
`AlgebraicGeometry.Space.ChartGlueingData`, whose data are indexed by the small étale sites of
the *charts* — and records that two inputs are missing.  This file supplies the first of them:
the two indexings of restriction agree.

Concretely, restriction to a chart and the chartwise inverse image of Stacks 03G2, part (3), are
restriction to a slice and the slice pullback, read through the comparison equivalence of
Stacks 04M0.  The proof needs the identification of Stacks 04M0 as a statement about the *named*
comparison functor rather than inside the existential quantifier of
`AlgebraicGeometry.Space.smallEtaleEquivalenceOverChart`, so that clause is reproved here as
`AlgebraicGeometry.Space.SmallEtale.chartLocalization_inducedTopology`.

## Main results

* `AlgebraicGeometry.Space.SmallEtale.chartLocalization_inducedTopology`: the small étale
  topology of a chart is induced along `AlgebraicGeometry.Space.SmallEtale.chartLocalization`
  from the localization of the small étale topology of `X` at the chart.  This is the first
  clause of Stacks 04M0, de-existentialised.
* `AlgebraicGeometry.Space.isEtale_chartToSpace` and
  `AlgebraicGeometry.Space.isEtale_chartMap`: the structure morphism of a chart and the morphism
  of algebraic spaces represented by a morphism of charts are étale, so that Stacks 03LQ applies
  to both.

## Implementation notes

The topology clause of Stacks 04M0 is reproved rather than extracted: the tagged statement
`AlgebraicGeometry.Space.smallEtaleEquivalenceOverChart` asserts the existence of an equivalence
with that property, so the property is not available as a lemma about
`AlgebraicGeometry.Space.SmallEtale.chartLocalizationEquivalence`, which is what
`CategoryTheory.Equivalence.sheafCongr` needs.  The proof here is the one in that file, with the
equivalence fixed; nothing in it uses the algebraicity hypothesis of the tagged statement, which
is why it can be dropped.  No new `@[stacks 04M0]` site is added: the tag's parts are already
covered.

The structure-sheaf clause needs no reproof.  The structure presheaf is the underlying object of
the big fppf site of `S`, followed by global regular functions, so the clause of Stacks 04M0
asserting that the comparison preserves that underlying object —
`AlgebraicGeometry.Space.SmallEtale.chartLocalization_comp_forget_comp_toOver`, which is already
stated for the named comparison functor — gives it by `congrArg`.  Passing from the presheaf to
the sheaf of commutative rings, and from there to the sheaf of rings over which modules are
taken, is `CategoryTheory.ObjectProperty.FullSubcategory.ext` and a second `congrArg`, since a
sheaf is its presheaf together with a proof.

With the topology identified, `CategoryTheory.Equivalence.sheafCongr` is applied to the *inverse*
of the equivalence of Stacks 04M0, because its hypothesis is a dense-subsite property of the
quasi-inverse of the equivalence it is given, and what Stacks 04M0 provides is the property of
`AlgebraicGeometry.Space.SmallEtale.chartLocalization` itself.

Both comparisons are then instances of `CategoryTheory.Functor.sheafPushforwardContinuousComp'`,
because Stacks 03LQ rewrites the inverse image of an étale morphism as restriction along
postcomposition: the chartwise inverse image and the slice pullback become restrictions along two
isomorphic composites of functors of sites.  For the structure morphism of a chart the two
composites are even equal, which is `AlgebraicGeometry.Space.chartLocalization_comp_forget`.

The continuity instances of `AlgebraicGeometry.Space.SmallEtale.chartLocalization` are passed to
`CategoryTheory.Functor.sheafPushforwardContinuousComp'` explicitly.  They are instances, and
they are found by `infer_instance` when the goal is stated on its own, but not when the same goal
arises as a subgoal of that definition — not even with the instance in the local context.  The
two chart-shaped instances
`AlgebraicGeometry.Space.isDenseSubsite_chartLocalization_chartSpace` and
`AlgebraicGeometry.Space.isContinuous_chartLocalization_chartSpace` exist for the same reason:
instance search does not unfold `AlgebraicGeometry.Space.chartOver`, so a statement about
`AlgebraicGeometry.Space.chartSpace` is not matched by one about the represented presheaf.  The
two instances
`AlgebraicGeometry.Space.SmallEtale.isDenseSubsite_chartLocalizationEquivalence_functor` and
`AlgebraicGeometry.Space.SmallEtale.isContinuous_chartLocalizationEquivalence_functor` are the
same restatement one step further out: the comparison *equivalence* is a definition, so instance
search does not reduce its `CategoryTheory.Equivalence.functor` projection to the comparison
functor either, and a result phrased in terms of the equivalence — which is the phrasing every
transport along it uses — sees no instance at all without them.

## What Stacks 03LS needed beyond this file

The second missing input is untouched here: that the canonical chartwise datum of a sheaf
satisfies the cocycle condition `AlgebraicGeometry.Space.ChartGlueingData.transition_comp`.  That
condition is stated through `AlgebraicGeometry.Space.chartInverseImageComp`, which is an
`CategoryTheory.Adjunction.leftAdjointUniq`, so it is the adjoint mate of an associativity
statement about `AlgebraicGeometry.Space.smallToposMorphism_comp`.  That associativity is now
`AlgebraicGeometry.Space.smallToposMorphism_comp_inverseImage_assoc`, and the cocycle itself is
`AlgebraicGeometry.Space.chartRestrictionComp_cocycle`, proved from it in
`StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleChartCanonicalGlueing`.

With both inputs in hand the equivalence is still not reached, and the reason is a third
statement that neither supplies — now
`AlgebraicGeometry.Space.chartInverseImage_overMapPullbackIso_comp` and
`AlgebraicGeometry.Space.chartRestriction_overPullbackIso_comp`, from which
`AlgebraicGeometry.Space.chartGlueingEquivalence` is built.  Transporting a chartwise glueing
datum — or a morphism of chartwise data — to the slice-indexed
`CategoryTheory.SiteGlueing.GlueingData` requires knowing that the two comparisons proved here
carry `AlgebraicGeometry.Space.chartRestrictionComp` and
`AlgebraicGeometry.Space.chartInverseImageComp` to `CategoryTheory.Sheaf.pushforwardOverMapIso`
and `CategoryTheory.GrothendieckTopology.overMapPullbackComp`.  This is a compatibility of the
chart-to-slice dictionary with the composition isomorphisms on both sides, not an associativity
statement about either side: `AlgebraicGeometry.Space.smallToposMorphism_inverseImageIso`, out of
which both comparisons here are built, is itself an
`CategoryTheory.Adjunction.leftAdjointUniq` conjugated by the comparison equivalences of
Stacks 03G1, so the compatibility is a statement relating the composition comparisons of two
different adjunction systems, of the kind
`AlgebraicGeometry.Space.smallToposMorphism_comp_inverseImage_eq_lComp` is for one of them.

What the comparisons here *do* give unconditionally is faithfulness of the chartwise
description, `AlgebraicGeometry.Space.chartGlueingFunctor_faithful`, which needs only the
object-level dictionary and not its compatibility with composition.

## References

* [Stacks Project, Tag 03LS](https://stacks.math.columbia.edu/tag/03LS)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
* [Stacks Project, Tag 03LQ](https://stacks.math.columbia.edu/tag/03LQ)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w u

namespace AlgebraicGeometry.Space.SmallEtale

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- The topology of the small étale site of the presheaf represented by the source of an étale
chart `X` of `F` is the topology induced from the localization of the small étale topology of `F`
at `X` along `AlgebraicGeometry.Space.SmallEtale.chartLocalization`.

This is the first clause of `AlgebraicGeometry.Space.smallEtaleEquivalenceOverChart`
(Stacks 04M0), stated for the named equivalence rather than inside its existential quantifier,
which is what makes it usable as the hypothesis of
`CategoryTheory.Equivalence.sheafCongr`. -/
theorem chartLocalization_inducedTopology (X : SmallEtale B S hS F) :
    (chartLocalization B S hS F X).inducedTopology ((topology B S hS F).over X) =
      topology B S hS (yoneda.obj ((toOver B S hS F).obj X)) := by
  let U := (toOver B S hS F).obj X
  let e := chartLocalizationEquivalence B S hS F X
  let Φ := e.functor
  let Ψ := e.inverse
  let PF := precoverage B S hS F
  let Psrc := precoverage B S hS (yoneda.obj U)
  let Q := PF.comap (Over.forget X)
  let K := Psrc.toGrothendieck
  let L := Q.toGrothendieck
  have hΦcov : CoverPreserving K L Φ := by
    refine coverPreserving_of_generators Φ Psrc L ?_
    intro A R hR
    obtain ⟨E, rfl, hE⟩ := (mem_precoverage_iff B S hS (yoneda.obj U)).mp hR
    rw [← Sieve.generate_map_eq_functorPushforward]
    refine Precoverage.generate_mem_toGrothendieck ?_
    change Presieve.map (Over.forget X) (Presieve.map Φ E.presieve₀) ∈
      PF ((Over.forget X).obj (Φ.obj A))
    refine (mem_precoverage_iff B S hS F).2 ⟨E.map (Φ ⋙ Over.forget X), ?_, ?_⟩
    · simp [PreZeroHypercover.presieve₀_map]
    · exact hE
  have hΨcov : CoverPreserving L K Ψ := by
    refine coverPreserving_of_generators Ψ Q K ?_
    intro A R hR
    change R.map (Over.forget X) ∈ PF ((Over.forget X).obj A) at hR
    obtain ⟨E, hEeq, hE⟩ := (mem_precoverage_iff B S hS F
      (X := (Over.forget X).obj A) (R := R.map (Over.forget X))).mp hR
    let E' : PreZeroHypercover.{u + 1} A :=
      { I₀ := E.I₀
        X i := Over.mk (E.f i ≫ A.hom)
        f i := Over.homMk (E.f i) (by simp) }
    have hsub : E'.presieve₀ ≤ R := by
      intro Z f hf
      obtain ⟨i⟩ := hf
      have hi : (R.map (Over.forget X)) (E.f i) := by
        rw [hEeq]; exact E.presieve₀_f i
      obtain ⟨T, hT, g, hg, hfac⟩ := Presieve.map_iff.mp hi
      obtain ⟨T₀, tHom, rfl⟩ := T.mk_surjective
      obtain rfl : T₀ = E.X i := by simpa using hT
      have hglef : g.left = E.f i := by simpa using hfac
      obtain rfl : tHom = E.f i ≫ A.hom := by
        have hw := Over.w g
        simpa [hglef] using hw.symm
      have hgf : g = E'.f i := Over.OverMorphism.ext hglef
      simpa [hgf] using hg
    have hE' : (E'.map Ψ).presieve₀ ∈ Psrc (Ψ.obj A) := by
      refine (mem_precoverage_iff B S hS (yoneda.obj U)
        (X := Ψ.obj A) (R := (E'.map Ψ).presieve₀)).2 ⟨E'.map Ψ, rfl, ?_⟩
      exact hE
    have hle : Sieve.generate (E'.presieve₀.map Ψ) ≤ Sieve.generate (R.map Ψ) := by
      rw [Sieve.generate_map_eq_functorPushforward, Sieve.generate_map_eq_functorPushforward]
      exact Sieve.functorPushforward_monotone Ψ A (Sieve.generate_mono hsub)
    rw [← Sieve.generate_map_eq_functorPushforward]
    refine K.superset_covering hle ?_
    simpa [PreZeroHypercover.presieve₀_map] using (Precoverage.generate_mem_toGrothendieck hE')
  have hΨcocont : Ψ.IsCocontinuous L K :=
    (e.symm.toAdjunction.isCocontinuous_iff_coverPreserving L K).2 hΦcov
  have hΦcocont : Φ.IsCocontinuous K L :=
    (e.toAdjunction.isCocontinuous_iff_coverPreserving K L).2 hΨcov
  have hΦcont : Φ.IsContinuous K L := Functor.isContinuous_iff_coverPreserving.2 hΦcov
  have hDense : Φ.IsDenseSubsite K L := Equivalence.isDenseSubsite_functor_of_isCocontinuous K L e
  have hrestricted : Φ.restrictedTopology L = K := by
    ext A R
    rw [Functor.mem_restrictedTopology_iff]
    exact hDense.functorPushforward_mem_iff
  have hLeq : (topology B S hS F).over X = L := over_topology_eq B S hS F X
  rw [hLeq]
  exact Φ.restrictedTopology_eq_inducedTopology_of_isContinuous hrestricted

/-- The comparison functor of Stacks 04M0 is an equivalence of categories. -/
instance isEquivalence_chartLocalization (X : SmallEtale B S hS F) :
    (chartLocalization B S hS F X).IsEquivalence :=
  (chartLocalizationEquivalence B S hS F X).isEquivalence_functor

/-- The comparison functor of Stacks 04M0 is a dense subsite inclusion for the small étale
topology of the chart and the localization of the small étale topology of `F` at the chart. -/
instance isDenseSubsite_chartLocalization (X : SmallEtale B S hS F) :
    (chartLocalization B S hS F X).IsDenseSubsite
      (topology B S hS (yoneda.obj ((toOver B S hS F).obj X)))
      ((topology B S hS F).over X) := by
  rw [← chartLocalization_inducedTopology B S hS F X]
  infer_instance

/-- The comparison functor of Stacks 04M0 is continuous for the small étale topology of the
chart and the localization of the small étale topology of `F` at the chart, so restriction of
sections along it carries sheaves to sheaves.

This is an immediate consequence of
`AlgebraicGeometry.Space.SmallEtale.isDenseSubsite_chartLocalization`, but the implication is
applied here by hand: searching for the dense-subsite hypothesis as a subgoal of Mathlib's
`CategoryTheory.Functor.IsDenseSubsite.instIsContinuous` does not find that instance. -/
instance isContinuous_chartLocalization (X : SmallEtale B S hS F) :
    (chartLocalization B S hS F X).IsContinuous
      (topology B S hS (yoneda.obj ((toOver B S hS F).obj X)))
      ((topology B S hS F).over X) :=
  @Functor.IsDenseSubsite.instIsContinuous _ _ _ _ _ _ _
    (isDenseSubsite_chartLocalization B S hS F X)

/-- `AlgebraicGeometry.Space.SmallEtale.isDenseSubsite_chartLocalization`, phrased for the
functor of the comparison *equivalence* of Stacks 04M0, which is the form typeclass search can
use: the two statements are definitionally equal, but
`AlgebraicGeometry.Space.SmallEtale.chartLocalizationEquivalence` is a definition and instance
search does not unfold its `CategoryTheory.Equivalence.functor` projection. -/
instance isDenseSubsite_chartLocalizationEquivalence_functor (X : SmallEtale B S hS F) :
    (chartLocalizationEquivalence B S hS F X).functor.IsDenseSubsite
      (topology B S hS (yoneda.obj ((toOver B S hS F).obj X)))
      ((topology B S hS F).over X) :=
  isDenseSubsite_chartLocalization B S hS F X

/-- `AlgebraicGeometry.Space.SmallEtale.isContinuous_chartLocalization`, phrased for the functor
of the comparison *equivalence* of Stacks 04M0, which is the form typeclass search can use.  This
is what lets a sheaf on the localization of the small étale site of `F` at the chart be restricted
along the equivalence rather than along the bare functor. -/
instance isContinuous_chartLocalizationEquivalence_functor (X : SmallEtale B S hS F) :
    (chartLocalizationEquivalence B S hS F X).functor.IsContinuous
      (topology B S hS (yoneda.obj ((toOver B S hS F).obj X)))
      ((topology B S hS F).over X) :=
  isContinuous_chartLocalization B S hS F X

end AlgebraicGeometry.Space.SmallEtale

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-- `AlgebraicGeometry.Space.SmallEtale.isDenseSubsite_chartLocalization` phrased for the
algebraic space `AlgebraicGeometry.Space.chartSpace` represented by the chart, which is the form
typeclass search can use: the two statements are definitionally equal, but the passage from
`chartSpace B S hS X U` to the represented presheaf unfolds
`AlgebraicGeometry.Space.chartOver`, which instance search does not do. -/
instance isDenseSubsite_chartLocalization_chartSpace (U : SmallEtale B S hS X.1) :
    (SmallEtale.chartLocalization B S hS X.1 U).IsDenseSubsite
      (SmallEtale.topology B S hS (chartSpace B S hS X U).1)
      ((SmallEtale.topology B S hS X.1).over U) :=
  SmallEtale.isDenseSubsite_chartLocalization B S hS X.1 U

/-- Continuity of the comparison functor of Stacks 04M0, in the form typeclass search can use.
It is an immediate consequence of
`AlgebraicGeometry.Space.isDenseSubsite_chartLocalization_chartSpace`, but the implication is
applied here by hand: searching for the dense-subsite hypothesis as a subgoal of Mathlib's
`CategoryTheory.Functor.IsDenseSubsite.instIsContinuous` does not find that instance, whereas
the same goal stated on its own is discharged by `infer_instance`. -/
instance isContinuous_chartLocalization_chartSpace (U : SmallEtale B S hS X.1) :
    (SmallEtale.chartLocalization B S hS X.1 U).IsContinuous
      (SmallEtale.topology B S hS (chartSpace B S hS X U).1)
      ((SmallEtale.topology B S hS X.1).over U) :=
  @Functor.IsDenseSubsite.instIsContinuous _ _ _ _ _ _ _
    (isDenseSubsite_chartLocalization_chartSpace B S hS X U)

/-- The structure morphism of an étale scheme chart is an étale morphism of algebraic spaces:
that is the defining property of the object of the spaces-étale site it becomes under the
comparison functor of Stacks 03G1. -/
theorem isEtale_chartToSpace (U : SmallEtale B S hS X.1) :
    IsEtale B S hS (chartToSpace B S hS X U).hom :=
  ((comparisonFunctor B S hS X).obj U).2

/-- The morphism of algebraic spaces represented by a morphism of étale scheme charts is étale:
it is the Yoneda morphism of a morphism of the big fppf site factoring one étale chart of `X`
through another, which is étale by cancellation between two étale charts. -/
theorem isEtale_chartMap {V U : SmallEtale B S hS X.1} (f : V ⟶ U) :
    IsEtale B S hS (chartMap B S hS X f).hom :=
  isEtale_of_presheaf_etale B S hS
    (SmallEtale.presheaf_etale_yoneda_map B S hS ((SmallEtale.toOver B S hS X.1).map f)
      V.property U.property (CostructuredArrow.w f.hom))

end AlgebraicGeometry.Space

end
