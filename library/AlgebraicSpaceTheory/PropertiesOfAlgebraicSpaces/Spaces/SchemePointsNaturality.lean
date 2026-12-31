/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ConstructiblePoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented

/-!
# The points of a representable presheaf and of its scheme

## Main results

* `AlgebraicGeometry.Space.schemePointsHomeomorph_symm_naturality`: the homeomorphism between the
  points of a representable presheaf and those of its scheme is natural.

## References

* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Topology
open scoped Set.Notation

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The homeomorphism from the points of a scheme to those of the presheaf that it represents is
natural. -/
theorem schemePointsHomeomorph_symm_naturality {U V : BigFppfOver B S hS} (g : U ⟶ V)
    (x : (BigFppfOver.toScheme B S hS).obj U) :
    pointsMap B S hS (yoneda.obj U) (yoneda.map g)
        ((schemePointsHomeomorph B S hS U).symm x) =
      (schemePointsHomeomorph B S hS V).symm ((BigFppfOver.toScheme B S hS).map g x) := by
  apply (schemePointsHomeomorph B S hS V).injective
  rw [Homeomorph.apply_symm_apply, schemePointsHomeomorph_apply,
    pointsToScheme_pointsMap_yoneda, ← schemePointsHomeomorph_apply,
    Homeomorph.apply_symm_apply]

end AlgebraicGeometry.Space
