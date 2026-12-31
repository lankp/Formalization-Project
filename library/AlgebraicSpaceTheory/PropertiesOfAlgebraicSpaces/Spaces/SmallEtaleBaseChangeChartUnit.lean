/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleBaseChangeChartUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SectionsColimitDescent
public import SchemeTheory.LimitsOfSchemes.IndexHomUniverse
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import Preliminaries.ModulesOnSites.Sheaf.PullbackUnitGenerators
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSpellingBridge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardChartComparison

/-!
# The direct image of modules along a representable morphism on étale charts

Let `f : X ⟶ Y` be a representable morphism of algebraic spaces. The sections over an étale chart
`V` of `Y` of the direct image `f_*N` (Stacks 03LU) are the sections of `N` over the chart `V ×_Y X`
of `X`. This file gives this projection for sheaves of sets, and shows that the comparison of the
two descriptions of `f_*N` is this projection on sections.

## Main definitions

* `AlgebraicGeometry.Space.chartSetProj`: the projection to the sections over `V ×_Y X`.

## Main results

* `AlgebraicGeometry.Space.modulePushforwardChartIso_hom_app_chartSetProj`: the comparison of the
  direct images of modules is the projection.

## References

* [Stacks Project, Tag 03LQ](https://stacks.math.columbia.edu/tag/03LQ)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open DCAG.Sheaves.RingedToposModules DCAG.Sheaves.ToposPullback

universe u

attribute [local instance] AlgebraicGeometry.Space.isContinuous_smallBaseChange
attribute [local instance]
  AlgebraicGeometry.Space.preservesFiniteProducts_smallBaseChange_sheafPushforwardContinuous

/-- Let the isomorphism `β` of functors to sheaves of modules be an isomorphism `α : F ≅ G` followed
by the transport along an equality `G = H`. It sends a section `z` to `t` if `t` is the transport of
the image of `z` under `α`. -/
private theorem hom_app_val_app_of_eq_trans_eqToIso {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat} {D : Type*} [Category* D]
    {F G H : D ⥤ SheafOfModules R} {β : F ≅ H} (α : F ≅ G) (E : G = H) (h : β = α ≪≫ eqToIso E)
    (N : D) (U : Cᵒᵖ) (z : (F.obj N).val.obj U) (t : (H.obj N).val.obj U)
    (ht : HEq ((α.hom.app N).val.app U z) t) : (β.hom.app N).val.app U z = t := by
  subst E h
  exact eq_of_heq ht

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hrep : yoneda.relativelyRepresentable f.hom)

/-- The projection of a section over `V` of the direct image of a sheaf of sets `F` to a section of
`F` over `V ×_Y X`. -/
def chartSetProj (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) (V : SmallEtale B S hS Y.1)
    (z : ((smallEtaleDirectImage B S hS f).obj F).obj.obj (op V)) :
    F.obj.obj (op ((smallBaseChange B S hS f hrep).obj V)) :=
  chartRanApp B S hS f hrep F.obj V
    (((smallEtaleComparisonRanIso B S hS X).hom.app F).hom.app
      (op (chartBaseChange B S hS f V)) z)

/-- The comparison of the direct image of modules with the restriction along base change of charts
is an isomorphism that is `chartSetProj` on sections, followed by the transport along an
equality. -/
private theorem exists_modulePushforwardChartIso_eq (N : Modules.{u, u} B S hS X.1 X.2)
    (V : SmallEtale B S hS Y.1) (n : ((modulePushforward B S hS f).obj N).val.obj (op V)) :
    ∃ α : modulePushforward B S hS f ≅ _,
      modulePushforwardChartIso B S hS f hrep =
        α ≪≫ eqToIso (smallBaseChangeModulePushforward_eq B S hS f hrep) ∧
      (α.hom.app N).val.app (op V) n =
        chartSetProj B S hS f hrep (moduleSetSheaf B S hS X N) V n := by
  let J := SmallEtale.topology B S hS Y.1
  let O := structureRingSheaf B S hS X
  let β := smallEtaleDirectImageRanIso B S hS f ≪≫ chartRanIso B S hS f hrep
  let τ := pullbackModuleFunctorIsoOfNatIso J O β (chartRingSheafMap B S hS f hrep)
    (ringSheafMap_pullbackRingSheafMapOfNatTrans J O β.hom)
  let κ := Functor.isoWhiskerRight (restrictionModuleIso J
      (SmallEtale.topology B S hS X.1) (smallBaseChange B S hS f hrep) O)
    (SheafOfModules.restrictScalars (chartRingSheafMap B S hS f hrep))
  exact ⟨Functor.isoWhiskerRight (τ ≪≫ κ)
    (SheafOfModules.restrictScalars (structureSharp B S hS f)), rfl, rfl⟩

/-- On sections over an étale chart, the comparison of the direct image of modules with the
restriction along base change of charts is the projection `chartSetProj`. -/
theorem modulePushforwardChartIso_hom_app_chartSetProj
    (N : Modules.{u, u} B S hS X.1 X.2) (V : SmallEtale B S hS Y.1)
    (n : ((modulePushforward B S hS f).obj N).val.obj (op V)) :
    ((modulePushforwardChartIso B S hS f hrep).hom.app N).val.app (op V) n =
      chartSetProj B S hS f hrep (moduleSetSheaf B S hS X N) V n := by
  obtain ⟨α, h, h'⟩ := exists_modulePushforwardChartIso_eq B S hS f hrep N V n
  exact hom_app_val_app_of_eq_trans_eqToIso α _ h N (op V) n _ (heq_of_eq h')

/-- The projection of the unit `M ⟶ f_*f^*M` of modules is that of the unit for the morphism of
ringed topoi given by `f`. -/
theorem chartSetProj_modulePullbackAdjunction_unit (M : Modules.{u, u} B S hS Y.1 Y.2)
    (V : SmallEtale B S hS Y.1) (x : M.val.obj (op V)) :
    chartSetProj B S hS f hrep
        (moduleSetSheaf B S hS X ((modulePullback B S hS f).obj M)) V
        (((modulePullbackAdjunction B S hS f).unit.app M).val.app (op V) x) =
      chartSetProj B S hS f hrep
        (moduleSetSheaf B S hS X ((modulePullback B S hS f).obj M)) V
        (((pullbackAdjPushforwardModules
          (smallEtaleRingedToposModulesHom B S hS f)).unit.app M).val.app (op V) x) :=
  congrArg (chartSetProj B S hS f hrep
    (moduleSetSheaf B S hS X ((modulePullback B S hS f).obj M)) V)
    (modulePullbackAdjunction_unit_val_app B S hS f M (op V) x)

end AlgebraicGeometry.Space
