/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SliceAssociatedModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSchemeSite
public import SchemeTheory.TopologiesOnSchemes.SiteStructureSheaf

/-!
# The slice of the small étale site at a chart is continuous over the fpqc site

Let $F$ be an algebraic space over $S$ and $X$ an étale chart of $F$ with underlying scheme $U$. The
functor from the charts over $X$ to the schemes over $U$ preserves fibre products and is continuous
for the fpqc topology. So an fpqc sheaf on the schemes over $U$ restricts to a sheaf on the slice at
$X$.

## Main results

* `AlgebraicGeometry.Space.SmallEtale.instPreservesPullbacksSliceToOver`: the functor preserves
  fibre products.
* `AlgebraicGeometry.Space.SmallEtale.instIsContinuousSliceToOver`: the functor is continuous.

## References

* [Stacks Project, Tag 03DT](https://stacks.math.columbia.edu/tag/03DT)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w w' v u v' u'

namespace AlgebraicGeometry.Space.SmallEtale

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (X : SmallEtale B S hS F)

/-- The functor from the charts over $X$ to the schemes over $U$ preserves fibre products. -/
instance instPreservesPullbacksSliceToOver :
    PreservesLimitsOfShape WalkingCospan (sliceToOver B S hS F X) :=
  Limits.preservesLimitsOfShape_overPost_of_isConnected _

/-- The functor from the charts over $X$ to the schemes over $U$ is continuous for the fpqc
topology. -/
instance instIsContinuousSliceToOver : (sliceToOver B S hS F X).IsContinuous
    ((topology B S hS F).over X)
    (Scheme.fpqcTopology.{u}.over (chartScheme X)) :=
  have : (toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).IsContinuous
      (topology B S hS F) Scheme.fpqcTopology.{u} := isContinuous_toScheme B S hS F
  Functor.isContinuous_of_coverPreserving
    (DCAG.Sites.compatiblePreserving_of_preservesPullbacks _ _)
    (CoverPreserving.overPost (F := toOver B S hS F ⋙ BigFppfOver.toScheme B S hS) X
      (CoverPreserving.of_isContinuous _ _ _))

end AlgebraicGeometry.Space.SmallEtale

end
