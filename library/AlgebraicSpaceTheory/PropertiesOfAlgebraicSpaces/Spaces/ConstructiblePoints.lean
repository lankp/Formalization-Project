/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ConstructiblePoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.Constructible
public import Preliminaries.Topology.Constructible.Homeomorph
public import SchemeTheory.PropertiesOfSchemes.Constructible
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSiteObject
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints

/-!
# Étale-locally constructible subsets of an algebraic space

A subset of the points of an algebraic space over `S` is *étale locally constructible* when
its inverse image on every étale scheme chart is locally constructible. That condition can
equivalently be tested on affine étale charts, where it becomes constructibility, or on a
single surjective étale chart.

Both comparisons rest on clause (1) of Tag 03BX: the point space of a represented presheaf is
homeomorphic to the representing scheme, so the conditions are statements about subsets of
schemes. The affine comparison is then the corresponding statement for schemes, Tag 054C,
together with the fact that an affine open of an object of the site is again an object of the
site; the one-chart comparison is descent of local constructibility along a surjective étale
morphism of schemes, applied to a chart of the fibre product of the two charts.

## Implementation notes

`AlgebraicGeometry.Space.pointTopology` is a plain definition rather than an instance and is
made a local instance here. The definition of Tag 0ECU is condition (1) of Tag 0ECT, so the
two comparisons are stated with it on the left-hand side.

## References

* [Stacks Project, Tag 0ECT](https://stacks.math.columbia.edu/tag/0ECT)
* [Stacks Project, Tag 0ECU](https://stacks.math.columbia.edu/tag/0ECU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Topology
open scoped Set.Notation

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Naturality of the identification of the points of a represented presheaf with the points
of the representing scheme, read through the inverse homeomorphism. -/
theorem schemePointsHomeomorph_symm_naturality {U V : BigFppfOver B S hS} (g : U ⟶ V)
    (x : (BigFppfOver.toScheme B S hS).obj U) :
    pointsMap B S hS (yoneda.obj U) (yoneda.map g)
        ((schemePointsHomeomorph B S hS U).symm x) =
      (schemePointsHomeomorph B S hS V).symm ((BigFppfOver.toScheme B S hS).map g x) := by
  apply (schemePointsHomeomorph B S hS V).injective
  rw [Homeomorph.apply_symm_apply, schemePointsHomeomorph_apply,
    pointsToScheme_pointsMap, ← schemePointsHomeomorph_apply,
    Homeomorph.apply_symm_apply]

end AlgebraicGeometry.Space

end
