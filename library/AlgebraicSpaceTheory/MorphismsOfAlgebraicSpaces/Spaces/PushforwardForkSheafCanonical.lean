/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PushforwardForkSheafCanonical.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PushforwardForkSheafTransfer
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardParallelArrowCanonical
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardUnitArrowCanonical
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartEquivalenceClosure
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposLowerShriekUnit
public import Preliminaries.SitesAndSheaves.Density

/-!
# The sheaf sequence of an étale presentation with its canonical arrows

Let `f : X ⟶ Y` be a morphism of algebraic spaces, `U` a surjective étale chart of `X` and `R = U
×_X U`. Let `a : U ⟶ Y` and `b : R ⟶ Y` be the composites with `f`. For a sheaf of sets `G` on the
small étale site of `X`, the canonical arrows `f_*G ⟶ a_*(G|_U) ⇉ b_*(G|_R)` form a limiting fork.

## References

* [Stacks Project, Tag 03M8](https://stacks.math.columbia.edu/tag/03M8)
* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (G : Sheaf (SmallEtale.topology B S hS X.1) (Type u))

/-! ### Comparison of the arrows -/

/-- The two descriptions of the arrow `f_*G ⟶ a_*(G|_U)` agree: restriction to the chart, and the
direct image of the unit. -/
theorem sheafChartDirectImageUnit_eq_chartDirectImageUnitArrow (U : SmallEtale B S hS X.1) :
    sheafChartDirectImageUnit B S hS f G U =
      chartDirectImageUnitArrow B S hS f ((comparisonFunctor B S hS X).obj U).2 G :=
  Sheaf.hom_ext_iff.2
    (show chartDirectImageGeometricUnit B S hS f G U =
        (chartDirectImageUnitArrow B S hS f ((comparisonFunctor B S hS X).obj U).2 G).hom from
      ((Iso.eq_comp_inv (chartDirectImageSectionsIso B S hS f G U)).2
        (chartDirectImageUnitArrow_sectionsIso B S hS
          ((comparisonFunctor B S hS X).obj U).1.hom
          ((comparisonFunctor B S hS X).obj U).2 G f)).symm)

variable {U R : SmallEtale B S hS X.1}

/-- The two descriptions of the arrow `a_*(G|_U) ⟶ b_*(G|_R)` of a morphism of charts `R ⟶ U` agree.
-/
theorem sheafChartDirectImageParallel_eq_chartDirectImageParallelArrow (t : R ⟶ U) :
    sheafChartDirectImageParallel B S hS f G t =
      chartDirectImageParallelArrow B S hS f ((comparisonFunctor B S hS X).obj U).2
        (isEtale_chartMap B S hS X t) ((comparisonFunctor B S hS X).obj R).2
        (Over.w ((comparisonFunctor B S hS X).map t).hom) G :=
  Sheaf.hom_ext_iff.2
    (show chartDirectImageGeometricParallel B S hS f G t =
        (chartDirectImageParallelArrow B S hS f ((comparisonFunctor B S hS X).obj U).2
          (isEtale_chartMap B S hS X t) ((comparisonFunctor B S hS X).obj R).2
          (Over.w ((comparisonFunctor B S hS X).map t).hom) G).hom from
      directImageEtaleRestrictionParallel_eq_chartDirectImageParallelArrow B S hS
        ((comparisonFunctor B S hS X).obj U).1.hom ((comparisonFunctor B S hS X).obj U).2
        ((comparisonFunctor B S hS X).map t).hom.left (isEtale_chartMap B S hS X t) f G
        ((comparisonFunctor B S hS X).obj R).2
        (Over.w ((comparisonFunctor B S hS X).map t).hom))

/-! ### The canonical fork -/

/-- The composites of `f_*G ⟶ a_*(G|_U)` with the arrows of two morphisms of charts `R ⇉ U` agree.
-/
theorem fork_condition_chartDirectImageCanonical (t s : R ⟶ U) :
    chartDirectImageUnitArrow B S hS f ((comparisonFunctor B S hS X).obj U).2 G ≫
        chartDirectImageParallelArrow B S hS f ((comparisonFunctor B S hS X).obj U).2
          (isEtale_chartMap B S hS X t) ((comparisonFunctor B S hS X).obj R).2
          (Over.w ((comparisonFunctor B S hS X).map t).hom) G =
      chartDirectImageUnitArrow B S hS f ((comparisonFunctor B S hS X).obj U).2 G ≫
        chartDirectImageParallelArrow B S hS f ((comparisonFunctor B S hS X).obj U).2
          (isEtale_chartMap B S hS X s) ((comparisonFunctor B S hS X).obj R).2
          (Over.w ((comparisonFunctor B S hS X).map s).hom) G :=
  chartDirectImageUnitArrow_comp_parallelArrow_eq B S hS f
    ((comparisonFunctor B S hS X).obj U).2 (isEtale_chartMap B S hS X t)
    (isEtale_chartMap B S hS X s) ((comparisonFunctor B S hS X).obj R).2
    (Over.w ((comparisonFunctor B S hS X).map t).hom)
    (Over.w ((comparisonFunctor B S hS X).map s).hom) G

/-- Let `U` be a surjective étale chart of `X` and `R = U ×_X U`. For a sheaf of sets `G` on the
small étale site of `X`, the fork `f_*G ⟶ a_*(G|_U) ⇉ b_*(G|_R)` is a limit. -/
noncomputable def isLimitForkSheafChartDirectImageCanonical
    (hU : IsSurjective B S hS U.1.hom) {t s : R ⟶ U}
    (hR : IsPullback ((comparisonFunctor B S hS X).map t) ((comparisonFunctor B S hS X).map s)
      ((SpacesEtale.isTerminalFinal B S hS X).from ((comparisonFunctor B S hS X).obj U))
      ((SpacesEtale.isTerminalFinal B S hS X).from ((comparisonFunctor B S hS X).obj U))) :
    IsLimit (Fork.ofι
      (chartDirectImageUnitArrow B S hS f ((comparisonFunctor B S hS X).obj U).2 G)
      (fork_condition_chartDirectImageCanonical B S hS f G t s)) :=
  isLimitForkOfMap (𝟭 _) (fork_condition_sheafChartDirectImage B S hS f G t s)
    (isLimitForkSheafDirectImage B S hS f G hU hR) (Iso.refl _) (Iso.refl _)
    ((sheafChartDirectImageUnit_eq_chartDirectImageUnitArrow B S hS f G U).symm.trans
      (Category.comp_id _).symm)
    ((Category.id_comp _).trans
      ((sheafChartDirectImageParallel_eq_chartDirectImageParallelArrow B S hS f G t).symm.trans
        (Category.comp_id _).symm))
    ((Category.id_comp _).trans
      ((sheafChartDirectImageParallel_eq_chartDirectImageParallelArrow B S hS f G s).symm.trans
        (Category.comp_id _).symm))
    (fork_condition_chartDirectImageCanonical B S hS f G t s)

end AlgebraicGeometry.Space

end
