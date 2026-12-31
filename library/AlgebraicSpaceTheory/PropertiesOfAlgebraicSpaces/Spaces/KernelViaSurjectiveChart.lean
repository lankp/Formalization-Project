/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/KernelViaSurjectiveChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedSubspaceIdeals
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleCounitFork

/-!
# The kernel of the homomorphism of structure sheaves on a surjective chart

## Main results

* `AlgebraicGeometry.Space.injective_ran_map_of_isSurjective`: the restriction of functions to a
  surjective chart is injective.
* `AlgebraicGeometry.Space.injective_ranCounit_app`: the counit of the right Kan extension to étale
  spaces is injective on the sections over a chart.
* `AlgebraicGeometry.Space.chartProjection_app_eq_ranCounit_app`: the restriction of a section of
  the direct image to a chart, in terms of the right Kan extension.
* `AlgebraicGeometry.Space.injective_chartProjection_of_isSurjective`: the restriction of the
  sections of `f_*𝒪_X` over `V` to a chart that is surjective over `X ×_Y V` is injective.
* `AlgebraicGeometry.Space.ker_structureSharp_eq_of_isSurjective`: the kernel of `f♯` over `V` is
  that of the homomorphism to the functions of a chart that is surjective over `X ×_Y V`.

## References

* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03H7](https://stacks.math.columbia.edu/tag/03H7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open DCAG.Sheaves.ToposPullback

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] comparisonFunctor_full comparisonFunctor_faithful

/-! ### Restriction along a surjective chart -/

section Restriction

/-- The restriction of functions to a surjective chart is injective. -/
theorem injective_ran_map_of_isSurjective (X : AlgebraicSpaces B S hS)
    {W : SpacesEtale B S hS X} {V : SmallEtale B S hS X.1}
    (g : (comparisonFunctor B S hS X).obj V ⟶ W)
    (hg : IsSurjective B S hS ((SpacesEtale.toSpaces B S hS X).map g).hom) :
    Function.Injective
      (((comparisonFunctor B S hS X).op.ran.obj
        (structureSetSheaf B S hS X).obj).map g.op) := by
  obtain ⟨_, p, q, hpb⟩ := exists_etaleChart_isPullback_self B S hS X W V g
  exact (mono_iff_injective _).1 (mono_of_isLimit_fork
    (isLimitForkOfSurjectiveSingleton B S hS
      ((comparisonFunctor B S hS X).op.ran.obj (structureSetSheaf B S hS X).obj)
      (ran_isSheaf_of_isCocontinuous _ _ (structureSetSheaf B S hS X)) hg hpb
      (Presheaf.fork_condition_of_isPullback _ hpb)))

/-- The counit of the right Kan extension to étale spaces is injective on the sections over a chart.
-/
theorem injective_ranCounit_app (X : AlgebraicSpaces B S hS)
    (V : (SmallEtale B S hS X.1)ᵒᵖ) :
    Function.Injective
      (((comparisonFunctor B S hS X).op.ranCounit.app
        (structureSetSheaf B S hS X).obj).app V) :=
  ((isIso_iff_bijective _).1 inferInstance).1

end Restriction

/-! ### The kernel on one surjective chart -/

section ChartKernel

variable {X Y : AlgebraicSpaces B S hS}

/-- The restriction of a section of the direct image to a chart, in terms of the right Kan
extension. -/
theorem chartProjection_app_eq_ranCounit_app (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op)
    (a : ((comparisonFunctor B S hS X).op.ran.obj (structureSetSheaf B S hS X).obj).obj
      (op (chartBaseChange B S hS f V))) :
    (chartProjection B S hS f V j).app (structureSetSheaf B S hS X) a =
      ((comparisonFunctor B S hS X).op.ranCounit.app
          (structureSetSheaf B S hS X).obj).app j.right
        (((comparisonFunctor B S hS X).op.ran.obj
          (structureSetSheaf B S hS X).obj).map j.hom a) :=
  chartProjection_app_apply B S hS f V j a

/-- The restriction of the sections of `f_*𝒪_X` over `V` to a chart that is surjective over `X ×_Y
V` is injective. -/
theorem injective_chartProjection_of_isSurjective (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (j₀ : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op)
    (hj₀ : IsSurjective B S hS
      ((SpacesEtale.toSpaces B S hS X).map j₀.hom.unop).hom) :
    Function.Injective
      ((chartProjection B S hS f V j₀).app (structureSetSheaf B S hS X)) :=
  fun a b hab ↦
    injective_ran_map_of_isSurjective B S hS X j₀.hom.unop hj₀
      (injective_ranCounit_app B S hS X j₀.right
        (((chartProjection_app_eq_ranCounit_app B S hS f V j₀ a).symm.trans hab).trans
          (chartProjection_app_eq_ranCounit_app B S hS f V j₀ b)))

/-- The kernel of `f♯` over `V` is that of the homomorphism to the functions of a chart that is
surjective over `X ×_Y V`. -/
theorem ker_structureSharp_eq_of_isSurjective (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (j₀ : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op)
    (hj₀ : IsSurjective B S hS
      ((SpacesEtale.toSpaces B S hS X).map j₀.hom.unop).hom) :
    RingHom.ker ((structureSharp B S hS f).hom.app (op V)).hom =
      RingHom.ker (chartPullbackRingHom B S hS f V j₀) := by
  refine le_antisymm (fun a ha ↦ (mem_ker_structureSharp_iff B S hS f V a).1 ha j₀)
    (fun a ha ↦ (mem_ker_structureSharp_iff B S hS f V a).2
      ((structureMapApp_eq_zero_iff B S hS f V a).1 ?_))
  exact injective_chartProjection_of_isSurjective B S hS f V j₀ hj₀
    ((chartProjection_structureMapApp B S hS f V j₀ a).trans
      ((RingHom.mem_ker.1 ha).trans (chartProjection_ringZeroObj B S hS f V j₀).symm))

end ChartKernel

end AlgebraicGeometry.Space

end
