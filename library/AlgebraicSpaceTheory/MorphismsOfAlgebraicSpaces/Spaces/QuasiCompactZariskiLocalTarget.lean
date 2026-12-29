/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiCompactZariskiLocalTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.CoproductClopenSubspaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenImmersionCoverRepresentable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactEtaleLocalTarget

/-!
# Quasi-compactness of a morphism of algebraic spaces is Zariski-local on the target

A morphism `f : X ⟶ Y` of algebraic spaces over a scheme `S` is quasi-compact if and only if
there is a Zariski covering `Y = ⋃ Y i` such that each `f⁻¹(Y i) ⟶ Y i` is quasi-compact.

A Zariski covering of `Y` is a family of open subspaces `W i` of `Y` whose point sets cover the
space of points of `Y`, and the morphism `f⁻¹(W i) ⟶ W i` is the projection
`pullback.snd f (W i).ι`.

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

/-- The point set of the range of a monomorphism of presheaves is the image of its map on
points. -/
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
