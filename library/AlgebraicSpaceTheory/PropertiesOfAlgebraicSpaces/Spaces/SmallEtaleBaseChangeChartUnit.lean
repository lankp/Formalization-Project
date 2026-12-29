/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleBaseChangeChartUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardChartComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompIsoEtaleRestriction
public import Preliminaries.Categories.Adjunction.ConjugateCompTransfer
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSharpUnit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleInverseImageIsoComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSpellingBridge

/-!
# The chart projection of the unit of étale restriction of modules

Let `f : X ⟶ Y` be an étale *representable* morphism of algebraic spaces over a scheme `S`
contained in a big fppf site `B`.  Restriction of modules along `f` has two right adjoints in
this development — the direct image `AlgebraicGeometry.Space.modulePushforward` of Stacks 03LU,
read through the identification of Stacks 03LW, and restriction of sections along base change of
étale scheme charts, `AlgebraicGeometry.Space.smallBaseChangeModulePushforward` — and therefore
two comparisons of them: the adjoint-canonical
`AlgebraicGeometry.Space.smallBaseChangeModulePushforwardIso`, which is
`CategoryTheory.Adjunction.rightAdjointUniq`, and the hand-built
`AlgebraicGeometry.Space.modulePushforwardChartIso` of
`PropertiesOfAlgebraicSpaces/Spaces/ModulePushforwardChartComparison.lean`, which is built
through the right Kan extension form of the direct image of sheaves of sets and so mentions
neither adjunction.

The implementation notes of
`StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleBaseChangeAdjunctionComp.lean` record that
**(†)**, the statement that those two comparisons agree, is the one new input the repaired route
to Stacks 03LY needs, and that it is not of the same kind as the three coherences that route had
already been found circular in: it is a statement at a *single* morphism, and both of the things
it compares have a description on sections.  This file carries out the part of (†) that is about
sections, and reduces (†) itself to one equation of units.  **(†) is not proved here**; see
"What is not done".

## Main definitions

* `AlgebraicGeometry.Space.chartSetProj` and `AlgebraicGeometry.Space.chartModProj` are the chart
  projection of a section of the direct image — of sheaves of sets and of modules respectively:
  the section's value at the base-changed chart `V ×_Y X`, read through the right Kan extension
  form of the direct image.
* `AlgebraicGeometry.Space.chartModuleTransportIso`,
  `AlgebraicGeometry.Space.chartModuleRestrictionIso`,
  `AlgebraicGeometry.Space.chartModuleInnerIso` and
  `AlgebraicGeometry.Space.chartModuleOuterIso` name the four factors of
  `AlgebraicGeometry.Space.modulePushforwardChartIso`, so that each can be evaluated on sections
  separately; `AlgebraicGeometry.Space.modulePushforwardChartIso_eq` is the resulting
  decomposition, which holds by `rfl`.

## Main results

* `AlgebraicGeometry.Space.modulePushforwardChartIso_hom_app_val_app`: **the hand-built
  comparison of the two direct images of modules is, on sections, the chart projection.**  So
  the hand-built comparison is computable on sections, which is what (†) needs of it.

## Implementation notes

**The Kan-extension bridge.**  `AlgebraicGeometry.Space.chartRanApp` is a projection of the
right Kan extension form of the direct image, whereas the unit of the set-level adjunction is
stated through the quasi-inverse of the comparison equivalence of Stacks 03G1.
`AlgebraicGeometry.Space.ranChartCone_π_ranIso_hom` identifies the two: the projection of the Kan
extension, read through `AlgebraicGeometry.Space.smallEtaleComparisonRanIso`, is the counit of
the comparison equivalence after restriction along the index morphism.  It is
`CategoryTheory.Adjunction.rightAdjointUniq_hom_app_counit` together with naturality, and it is
what lets `AlgebraicGeometry.Space.counitIso_hom_app_restrictionAdjunction_unit` — which computes
the unit at *every* index — be read at the initial index.

**The initial index and the counit of the adjunction of sites.**  At the base-changed chart the
morphism of charts that
`AlgebraicGeometry.Space.counitIso_hom_app_restrictionAdjunction_unit` produces from fullness of
the comparison functor is the counit of
`AlgebraicGeometry.Space.smallEtalePostcompBaseChangeAdjunction`, by
`AlgebraicGeometry.Space.eq_postcompBaseChangeCounit`: both have the cartesian projection as
their underlying morphism, and a morphism of charts out of a postcomposed chart is determined by
that (`AlgebraicGeometry.Space.postcompLeft_injective`).  This is what makes the set-level
result match the unit of the base-change adjunction, which is restriction along that same counit
by `rfl`.

**Elaboration: one declaration per definitional identity.**  Every step below is either a
`rfl` between two spellings of a map of sections or an application of one named lemma, and each
is a *separate* declaration.  That is not cosmetic: the heartbeat budget is per declaration, and
several of these identities cost a large fraction of one.  Two spellings in particular are only
definitionally equal and expensive to reconcile — the sections of
`AlgebraicGeometry.Space.modulePushforward` against those of the four-fold composite that
`AlgebraicGeometry.Space.smallBaseChangeModulePushforward_eq` identifies with base change, and
the ring sheaf of `AlgebraicGeometry.Space.Modules` against
`DCAG.Sheaves.RingedToposModules.structureRingSheaf` — so a proof that reconciles them twice
in one declaration does not elaborate.  The transport along
`AlgebraicGeometry.Space.smallBaseChangeModulePushforward_eq` is handled by
`DCAG.ChartUnit.trans_eqToIso_hom_app_val_app`, which takes the equality of functors as a
hypothesis on *variables* and substitutes it away, so that the `CategoryTheory.eqToIso` never
has to be unfolded at the concrete functors.

**Why the chart projection is defined twice.**  `AlgebraicGeometry.Space.chartModProj` and
`AlgebraicGeometry.Space.chartModProj'` are the same construction as
`AlgebraicGeometry.Space.chartSetProj`, with the section typed through the direct image of
*modules* rather than of the underlying sheaf of sets.  The two are interchangeable by `rfl`, but
only one of them is syntactically compatible with each library lemma, and inserting the
conversion is what the notes above say does not elaborate inside another step.

## Where (†) is finished

**(†) is proved in
`PropertiesOfAlgebraicSpaces/Spaces/SmallEtaleBaseChangeChartUnitTransport.lean`**, as
`AlgebraicGeometry.Space.smallBaseChangeModulePushforwardIso_eq_chartIso_symm`.  What that file
adds is a single sectionwise identity — that the chart projection of the unit of
`AlgebraicGeometry.Space.etaleModulePullbackAdjunction` at a module `M` over an étale chart `V`
of `Y` is the restriction of a section along the cartesian projection — together with the
assembly.  Every ingredient of that identity is proved here or in the library:

* the unit of Stacks 03LU is, on sections, the topos-level unit followed by the
  extension-of-scalars unit and the identification of Stacks 03LW — the first step by
  `AlgebraicGeometry.Space.modulePullbackAdjunction_unit_val_app`, the decomposition of the
  composite adjunction by `rfl`, and the topos-level step by
  `moduleSheafFunctor_map_inverseImageAdjDirectImageModules_unit_app` in
  `DCAG.Sheaves.RingedToposModules`;
* the two module comparisons move out to the chart by the naturality results above;
* at the chart they are the comparison of Stacks 03LQ, by
  `AlgebraicGeometry.Space.modulePullbackIsoEtaleModulePullback_hom_app_extendScalars_unit`;
* that comparison turns the topos-level unit into the set-level unit, by
  `AlgebraicGeometry.Space.smallEtaleDirectImage_map_inverseImageIso_adj_unit`;
* and the set-level unit projects to the restriction along the cartesian projection, by
  `AlgebraicGeometry.Space.chartSetProj_setRestrictionAdjunction_unit`.

What makes the assembly delicate is elaboration, not mathematics, and the two things it needs
are recorded in the implementation notes of that file: the transport of
`AlgebraicGeometry.Space.modulePullbackAdjunction_unit_val_app` *under* the chart projection
must be taken with `AlgebraicGeometry.Space.chartSetProj` rather than with
`AlgebraicGeometry.Space.chartModProj`, because the module-level projection makes the elaborator
compare two presheaves of modules whose sections at the pullback of a module are a sheafified
tensor product; and the imported sectionwise identity has to be restated in the consuming file
before it is used.

**No `@[stacks]` attribute is carried.**  Nothing here is an assertion of a numbered result: the
set-level statement is the reading on sections of the unit of Stacks 03LP and 03LQ, whose tags
sit on `AlgebraicGeometry.Space.smallToposMorphism_inverseImageIso` and its siblings, and the
rest are readings on sections of comparisons that already carry their tags.  In particular
Stacks 03LY and Stacks 03LZ are **not** registered here.

## References

* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
* [Stacks Project, Tag 03LQ](https://stacks.math.columbia.edu/tag/03LQ)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 03LY](https://stacks.math.columbia.edu/tag/03LY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open DCAG.Sheaves.RingedToposModules

namespace DCAG.ChartUnit

universe w vv uu

variable {CC : Type uu} [Category.{vv} CC] {J : GrothendieckTopology CC}

variable {R : Sheaf J RingCat.{w}}

/-- On sections, a composite of natural isomorphisms of functors to sheaves of sets acts as the
composite of the two actions. -/
theorem isoTrans_hom_app_hom_app_apply {DD : Type*} [Category DD]
    {F G H : DD ⥤ Sheaf J (Type w)} (al : F ≅ G) (be : G ≅ H) (N : DD) (U : CCᵒᵖ)
    (z : (F.obj N).obj.obj U) :
    ((al ≪≫ be).hom.app N).hom.app U z =
      (be.hom.app N).hom.app U ((al.hom.app N).hom.app U z) := rfl

/-- On sections, the composite of a natural isomorphism with the transport along an equality of
functors to sheaves of modules sends `z` to any section heterogeneously equal to the image of `z`
under the isomorphism. -/
theorem trans_eqToIso_hom_app_val_app {DD : Type*} [Category DD]
    {F G H : DD ⥤ SheafOfModules.{w} R} (al : F ≅ G) (E : G = H) (N : DD) (U : CCᵒᵖ)
    (z : (F.obj N).val.obj U) (t : (H.obj N).val.obj U)
    (ht : HEq ((al.hom.app N).val.app U z) t) :
    ((al ≪≫ eqToIso E).hom.app N).val.app U z = t := by
  subst E
  exact eq_of_heq ht

/-- Whiskering a natural isomorphism of functors to sheaves of modules by restriction of scalars
does not change its action on sections. -/
theorem isoWhiskerRight_restrictScalars_hom_app_val_app {R' : Sheaf J RingCat.{w}} {DD : Type*}
    [Category DD] {F G : DD ⥤ SheafOfModules.{w} R} (Th : F ≅ G) (rho : R' ⟶ R) (N : DD)
    (U : CCᵒᵖ) (z : ((F ⋙ SheafOfModules.restrictScalars rho).obj N).val.obj U) :
    ((Functor.isoWhiskerRight Th (SheafOfModules.restrictScalars rho)).hom.app N).val.app U z =
      (Th.hom.app N).val.app U z := rfl

end DCAG.ChartUnit

universe u

attribute [local instance] AlgebraicGeometry.Space.isContinuous_smallBaseChange
attribute [local instance]
  AlgebraicGeometry.Space.preservesFiniteProducts_smallBaseChange_sheafPushforwardContinuous

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-! ### The Kan-extension bridge -/

variable {X Y : AlgebraicSpaces B S hS}

/-! ### The set-level statement -/

open DCAG.Sheaves.ToposPullback in
/-- The isomorphism `restrictionModuleIso` acts as the identity on sections. -/
theorem restrictionModuleIso_hom_app_val_app (f : X ⟶ Y)
    (hrep : yoneda.relativelyRepresentable f.hom) (N : Modules.{u, u} B S hS X.1 X.2)
    (V : (SmallEtale B S hS Y.1)ᵒᵖ)
    (z : ((pullbackModuleFunctor.{u, u, u, u + 1, u, u + 1} (SmallEtale.topology B S hS Y.1)
        ((smallBaseChange B S hS f hrep).sheafPushforwardContinuous (Type u)
          (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1))
        (structureRingSheaf B S hS X)).obj N).val.obj V) :
    ((restrictionModuleIso (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1)
        (smallBaseChange B S hS f hrep) (structureRingSheaf B S hS X)).hom.app N).val.app V z =
      z := rfl

open DCAG.Sheaves.ToposPullback in
/-- On sections, the transport of the module structure along the chart comparison of sheaves of
sets acts as that comparison of the underlying sheaves of sets. -/
theorem pullbackModuleFunctorIsoOfNatIso_hom_app_val_app (f : X ⟶ Y)
    (hrep : yoneda.relativelyRepresentable f.hom) (N : Modules.{u, u} B S hS X.1 X.2)
    (V : (SmallEtale B S hS Y.1)ᵒᵖ)
    (n : ((modulePushforward B S hS f).obj N).val.obj V) :
    ((pullbackModuleFunctorIsoOfNatIso (SmallEtale.topology B S hS Y.1)
          (structureRingSheaf B S hS X)
          (smallEtaleDirectImageRanIso B S hS f ≪≫ chartRanIso B S hS f hrep)
          (chartRingSheafMap B S hS f hrep)
          (ringSheafMap_pullbackRingSheafMapOfNatTrans (SmallEtale.topology B S hS Y.1)
            (structureRingSheaf B S hS X)
            (smallEtaleDirectImageRanIso B S hS f ≪≫
              chartRanIso B S hS f hrep).hom)).hom.app N).val.app V n =
      ((smallEtaleDirectImageRanIso B S hS f ≪≫ chartRanIso B S hS f hrep).hom.app
        (Sheaf.moduleSheaf.{u, u, u + 1} (structureRingSheaf B S hS X) N)).hom.app V n := rfl

open DCAG.Sheaves.ToposPullback in
/-- The transport of the module structure along the chart comparison of sheaves of sets. -/
noncomputable def chartModuleTransportIso (f : X ⟶ Y)
    (hrep : yoneda.relativelyRepresentable f.hom) :=
  pullbackModuleFunctorIsoOfNatIso (SmallEtale.topology B S hS Y.1)
    (structureRingSheaf B S hS X)
    (smallEtaleDirectImageRanIso B S hS f ≪≫ chartRanIso B S hS f hrep)
    (chartRingSheafMap B S hS f hrep)
    (ringSheafMap_pullbackRingSheafMapOfNatTrans (SmallEtale.topology B S hS Y.1)
      (structureRingSheaf B S hS X)
      (smallEtaleDirectImageRanIso B S hS f ≪≫ chartRanIso B S hS f hrep).hom)

open DCAG.Sheaves.ToposPullback in
/-- The identification of the transported inverse image with restriction. -/
noncomputable def chartModuleRestrictionIso (f : X ⟶ Y)
    (hrep : yoneda.relativelyRepresentable f.hom) :=
  Functor.isoWhiskerRight
    (restrictionModuleIso (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1)
      (smallBaseChange B S hS f hrep) (structureRingSheaf B S hS X))
    (SheafOfModules.restrictScalars (chartRingSheafMap B S hS f hrep))

/-- The inner comparison of `modulePushforwardChartIso`. -/
noncomputable def chartModuleInnerIso (f : X ⟶ Y)
    (hrep : yoneda.relativelyRepresentable f.hom) :=
  chartModuleTransportIso B S hS f hrep ≪≫ chartModuleRestrictionIso B S hS f hrep

/-- The comparison of `modulePushforwardChartIso` before the transport of functors. -/
noncomputable def chartModuleOuterIso (f : X ⟶ Y)
    (hrep : yoneda.relativelyRepresentable f.hom) :=
  Functor.isoWhiskerRight (chartModuleInnerIso B S hS f hrep)
    (SheafOfModules.restrictScalars (structureSharp B S hS f))

/-- `modulePushforwardChartIso` is `chartModuleOuterIso` followed by the transport along
`smallBaseChangeModulePushforward_eq`. -/
theorem modulePushforwardChartIso_eq (f : X ⟶ Y)
    (hrep : yoneda.relativelyRepresentable f.hom) :
    modulePushforwardChartIso B S hS f hrep =
      chartModuleOuterIso B S hS f hrep ≪≫
        eqToIso (smallBaseChangeModulePushforward_eq B S hS f hrep) := rfl

open DCAG.Sheaves.RingedToposModules in
/-- The inner comparison on sections is the chart projection. -/
theorem chartModuleInnerIso_hom_app_val_app (f : X ⟶ Y)
    (hrep : yoneda.relativelyRepresentable f.hom) (N : Modules.{u, u} B S hS X.1 X.2)
    (V : SmallEtale B S hS Y.1)
    (n : ((modulePushforward B S hS f).obj N).val.obj (op V)) :
    ((chartModuleInnerIso B S hS f hrep).hom.app N).val.app (op V) n =
      chartRanApp B S hS f hrep
        (Sheaf.moduleSheaf.{u, u, u + 1} (structureRingSheaf B S hS X) N).obj V
        (((smallEtaleComparisonRanIso B S hS X).hom.app
            (Sheaf.moduleSheaf.{u, u, u + 1} (structureRingSheaf B S hS X) N)).hom.app
          (op (chartBaseChange B S hS f V)) n) := by
  refine Eq.trans (isoTrans_hom_app_val_app (chartModuleTransportIso B S hS f hrep)
    (chartModuleRestrictionIso B S hS f hrep) N (op V) n) ?_
  refine Eq.trans (DCAG.ChartUnit.isoWhiskerRight_restrictScalars_hom_app_val_app
    (DCAG.Sheaves.ToposPullback.restrictionModuleIso (SmallEtale.topology B S hS Y.1)
      (SmallEtale.topology B S hS X.1) (smallBaseChange B S hS f hrep)
      (structureRingSheaf B S hS X))
    (chartRingSheafMap B S hS f hrep) N (op V) _) ?_
  refine Eq.trans (restrictionModuleIso_hom_app_val_app B S hS f hrep N (op V) _) ?_
  refine Eq.trans
    (pullbackModuleFunctorIsoOfNatIso_hom_app_val_app B S hS f hrep N (op V) n) ?_
  exact DCAG.ChartUnit.isoTrans_hom_app_hom_app_apply (smallEtaleDirectImageRanIso B S hS f)
    (chartRanIso B S hS f hrep)
    (Sheaf.moduleSheaf.{u, u, u + 1} (structureRingSheaf B S hS X) N) (op V) n

open DCAG.Sheaves.RingedToposModules in
/-- The outer comparison on sections is the chart projection. -/
theorem chartModuleOuterIso_hom_app_val_app (f : X ⟶ Y)
    (hrep : yoneda.relativelyRepresentable f.hom) (N : Modules.{u, u} B S hS X.1 X.2)
    (V : SmallEtale B S hS Y.1)
    (n : ((modulePushforward B S hS f).obj N).val.obj (op V)) :
    ((chartModuleOuterIso B S hS f hrep).hom.app N).val.app (op V) n =
      chartRanApp B S hS f hrep
        (Sheaf.moduleSheaf.{u, u, u + 1} (structureRingSheaf B S hS X) N).obj V
        (((smallEtaleComparisonRanIso B S hS X).hom.app
            (Sheaf.moduleSheaf.{u, u, u + 1} (structureRingSheaf B S hS X) N)).hom.app
          (op (chartBaseChange B S hS f V)) n) :=
  (DCAG.ChartUnit.isoWhiskerRight_restrictScalars_hom_app_val_app
      (chartModuleInnerIso B S hS f hrep) (structureSharp B S hS f) N (op V) n).trans
    (chartModuleInnerIso_hom_app_val_app B S hS f hrep N V n)

open DCAG.Sheaves.RingedToposModules in
/-- The explicit form of the comparison, on sections. -/
theorem chartIsoExplicit_hom_app_val_app (f : X ⟶ Y)
    (hrep : yoneda.relativelyRepresentable f.hom) (N : Modules.{u, u} B S hS X.1 X.2)
    (V : SmallEtale B S hS Y.1)
    (n : ((modulePushforward B S hS f).obj N).val.obj (op V)) :
    ((chartModuleOuterIso B S hS f hrep ≪≫
          eqToIso (smallBaseChangeModulePushforward_eq B S hS f hrep)).hom.app N).val.app
        (op V) n =
      chartRanApp B S hS f hrep
        (Sheaf.moduleSheaf.{u, u, u + 1} (structureRingSheaf B S hS X) N).obj V
        (((smallEtaleComparisonRanIso B S hS X).hom.app
            (Sheaf.moduleSheaf.{u, u, u + 1} (structureRingSheaf B S hS X) N)).hom.app
          (op (chartBaseChange B S hS f V)) n) :=
  DCAG.ChartUnit.trans_eqToIso_hom_app_val_app (chartModuleOuterIso B S hS f hrep)
    (smallBaseChangeModulePushforward_eq B S hS f hrep) N (op V) n _
    (heq_of_eq (chartModuleOuterIso_hom_app_val_app B S hS f hrep N V n))

open DCAG.Sheaves.RingedToposModules in
/-- **The comparison of the direct images on sections is the chart projection.** -/
theorem modulePushforwardChartIso_hom_app_val_app (f : X ⟶ Y)
    (hrep : yoneda.relativelyRepresentable f.hom) (N : Modules.{u, u} B S hS X.1 X.2)
    (V : SmallEtale B S hS Y.1)
    (n : ((modulePushforward B S hS f).obj N).val.obj (op V)) :
    ((modulePushforwardChartIso B S hS f hrep).hom.app N).val.app (op V) n =
      chartRanApp B S hS f hrep
        (Sheaf.moduleSheaf.{u, u, u + 1} (structureRingSheaf B S hS X) N).obj V
        (((smallEtaleComparisonRanIso B S hS X).hom.app
            (Sheaf.moduleSheaf.{u, u, u + 1} (structureRingSheaf B S hS X) N)).hom.app
          (op (chartBaseChange B S hS f V)) n) :=
  (congrArg (fun e : modulePushforward B S hS f ≅
      smallBaseChangeModulePushforward.{u, u} B S hS f hrep ↦ (e.hom.app N).val.app (op V) n)
    (modulePushforwardChartIso_eq B S hS f hrep)).trans
    (chartIsoExplicit_hom_app_val_app B S hS f hrep N V n)

/-- The chart projection of a section of the direct image of sheaves of sets. -/
noncomputable def chartSetProj (f : X ⟶ Y) (hrep : yoneda.relativelyRepresentable f.hom)
    (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) (V : SmallEtale B S hS Y.1)
    (z : ((smallEtaleDirectImage B S hS f).obj F).obj.obj (op V)) :
    F.obj.obj (op ((smallBaseChange B S hS f hrep).obj V)) :=
  chartRanApp B S hS f hrep F.obj V
    (((smallEtaleComparisonRanIso B S hS X).hom.app F).hom.app
      (op (chartBaseChange B S hS f V)) z)

end AlgebraicGeometry.Space

end
