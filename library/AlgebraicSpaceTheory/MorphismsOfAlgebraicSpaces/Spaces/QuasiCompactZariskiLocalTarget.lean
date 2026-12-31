/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiCompactZariskiLocalTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.CoproductSummands
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactEtaleLocalTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenImmersionCoverRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# The points of the image of a monomorphism

The image of a monomorphism of presheaves has the same points as the monomorphism.

## References

* [Stacks Project, Tag 02YU](https://stacks.math.columbia.edu/tag/02YU)
* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
* [Stacks Project, Tag 03E3](https://stacks.math.columbia.edu/tag/03E3)
* [Stacks Project, Tag 03E4](https://stacks.math.columbia.edu/tag/03E4)
* [Stacks Project, Tag 03H4](https://stacks.math.columbia.edu/tag/03H4)
* [Stacks Project, Tag 03HE](https://stacks.math.columbia.edu/tag/03HE)
* [Stacks Project, Tag 03HF](https://stacks.math.columbia.edu/tag/03HF)
* [Stacks Project, Tag 03JV](https://stacks.math.columbia.edu/tag/03JV)
* [Stacks Project, Tag 03KG](https://stacks.math.columbia.edu/tag/03KG)
* [Stacks Project, Tag 09YC](https://stacks.math.columbia.edu/tag/09YC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `k : F ⟶ G` be a monomorphism of presheaves. The points of its image are the images of the
points of `F`. -/
theorem range_pointsMap_ι_subfunctorRange {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (k : F ⟶ G) [Mono k] :
    Set.range (pointsMap B S hS (Subfunctor.range k).toFunctor (Subfunctor.range k).ι) =
      Set.range (pointsMap B S hS F k) := by
  have hcomp : pointsMap B S hS F k =
      pointsMap B S hS (Subfunctor.range k).toFunctor (Subfunctor.range k).ι ∘
        pointsMap B S hS F (Subfunctor.toRange k) := by
    rw [← pointsMap_comp, Subfunctor.toRange_ι]
  rw [hcomp, Set.range_comp,
    (pointsMap_surjective_of_isIso B S hS (Subfunctor.toRange k)).range_eq, Set.image_univ]

end AlgebraicGeometry.Space

end
