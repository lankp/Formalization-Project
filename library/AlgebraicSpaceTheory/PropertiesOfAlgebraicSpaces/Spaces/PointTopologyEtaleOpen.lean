/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PointTopologyEtaleOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange

/-!
# Étale morphisms are open on points

## Main results

* `AlgebraicGeometry.Space.isOpenMap_pointsMap_of_presheafEtale`: an étale morphism of presheaves on
  the big fppf site of `S` is open on points.
* `AlgebraicGeometry.Space.isQuotientMap_pointsMap_of_presheafEtale`: if it is surjective on points,
  it is a quotient map on points.

## References

* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The base changes along schemes of an étale morphism of presheaves are open maps. -/
theorem presheafIsOpenMap_of_presheafEtale (f : F ⟶ G)
    (hf : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f) :
    (MorphismProperty.inverseImage (topologically @IsOpenMap : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f :=
  ⟨hf.rep, fun _ _ g fst snd sq ↦ by
    have : Etale ((BigFppfOver.toScheme B S hS).map snd) := hf.property g fst snd sq
    exact Scheme.Hom.isOpenMap ((BigFppfOver.toScheme B S hS).map snd)⟩

/-- An étale morphism of presheaves on the big fppf site of `S` is open on points. -/
theorem isOpenMap_pointsMap_of_presheafEtale (f : F ⟶ G)
    (hf : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f) :
    @IsOpenMap _ _ (pointTopology B S hS F) (pointTopology B S hS G)
      (pointsMap B S hS F f) :=
  isOpenMap_pointsMap_of_presheafIsOpenMap B S hS f
    (presheafIsOpenMap_of_presheafEtale B S hS f hf)

/-- An étale morphism of presheaves which is surjective on points is a quotient map on points. -/
theorem isQuotientMap_pointsMap_of_presheafEtale (f : F ⟶ G)
    (hf : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f)
    (hsurj : Function.Surjective (pointsMap B S hS F f)) :
    @Topology.IsQuotientMap _ _ (pointTopology B S hS F) (pointTopology B S hS G)
      (pointsMap B S hS F f) :=
  @IsOpenMap.isQuotientMap _ _ (pointsMap B S hS F f)
    (pointTopology B S hS F) (pointTopology B S hS G)
    (isOpenMap_pointsMap_of_presheafEtale B S hS f hf) (continuous_pointsMap B S hS f) hsurj

end AlgebraicGeometry.Space

end
