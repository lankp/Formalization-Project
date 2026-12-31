/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleOpenOnPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopologyUnique

/-!
# An étale morphism of algebraic spaces is open on points

## Main results

* `AlgebraicGeometry.Space.isOpenMap_pointsMap_of_isEtale`: an étale morphism of algebraic spaces
  over `S` is open on points.
* `AlgebraicGeometry.Space.isOpen_range_pointsMap_of_isEtale`: its image is open.

## References

* [Stacks Project, Tag 03IR](https://stacks.math.columbia.edu/tag/03IR)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- An étale morphism `X ⟶ Y` of algebraic spaces over `S` induces an open map $|X| \to |Y|$. -/
@[stacks 03IR]
theorem isOpenMap_pointsMap_of_isEtale (f : F ⟶ G) (hF : IsAlgebraicSpace B S hS F)
    (_hG : IsAlgebraicSpace B S hS G) (hf : IsEtale B S hS f) :
    @IsOpenMap _ _ (pointTopology B S hS F) (pointTopology B S hS G)
      (pointsMap B S hS F f) := by
  obtain ⟨U, p, hpSurj, hpEt⟩ := hF.exists_atlas
  have hsurj : Function.Surjective (pointsMap B S hS _ p) :=
    (presheafSurjective_iff_isSurjective_yoneda B S hS F hF U p).mp hpSurj
  intro W hW
  rw [← Set.image_preimage_eq W hsurj, ← Set.image_comp, ← pointsMap_comp]
  exact isOpenMap_pointsMap_of_presheafEtale B S hS (p ≫ f) (hf U p hpEt) _
    (@IsOpen.preimage _ _ (pointTopology B S hS _) (pointTopology B S hS F) _
      (continuous_pointsMap B S hS p) _ hW)

/-- The image of $|X| \to |Y|$ is open for an étale morphism `X ⟶ Y` of algebraic spaces over `S`.
-/
theorem isOpen_range_pointsMap_of_isEtale (f : F ⟶ G) (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (hf : IsEtale B S hS f) :
    @IsOpen _ (pointTopology B S hS G) (Set.range (pointsMap B S hS F f)) := by
  let _ : TopologicalSpace (points B S hS F) := pointTopology B S hS F
  let _ : TopologicalSpace (points B S hS G) := pointTopology B S hS G
  exact (isOpenMap_pointsMap_of_isEtale B S hS f hF hG hf).isOpen_range

end AlgebraicGeometry.Space

end
