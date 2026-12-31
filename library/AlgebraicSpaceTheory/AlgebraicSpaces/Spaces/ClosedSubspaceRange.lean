/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedSubspaceRange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas

/-!
# Closed subschemes of a representable algebraic space

Let `j : R ⟶ V` be a morphism of the big fppf site of a scheme `S` that is a closed immersion of
schemes. Then the range of `h_j : h_R ⟶ h_V` is a closed subspace of `h_V`.

## Main results

* `AlgebraicGeometry.Space.isClosedSubspace_range_yoneda_map`: the statement above.

## References

* [Stacks Project, Tag 02YU](https://stacks.math.columbia.edu/tag/02YU)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `j : R ⟶ V` be a morphism of the big fppf site of `S` that is a closed immersion of
schemes.  The range of `h_j : h_R ⟶ h_V` is a closed subspace of `h_V`. -/
theorem isClosedSubspace_range_yoneda_map {R V : BigFppfOver B S hS} (j : R ⟶ V)
    (hj : AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map j)) :
    IsClosedSubspace B S hS (Subfunctor.range (yoneda.map j)) := by
  have hp : IsClosedImmersion B S hS (yoneda.map j) :=
    (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
      (@AlgebraicGeometry.IsClosedImmersion.{u}) j).2 hj
  have : Mono j := (BigFppfOver.toScheme B S hS).mono_of_mono_map
    (inferInstanceAs (Mono ((BigFppfOver.toScheme B S hS).map j)))
  have heq : (asIso (Subfunctor.toRange (yoneda.map j))).inv ≫ yoneda.map j =
      (Subfunctor.range (yoneda.map j)).ι :=
    (Iso.inv_comp_eq _).2 (Subfunctor.toRange_ι _).symm
  refine ⟨isAlgebraicSpace_of_iso B S hS (asIso (Subfunctor.toRange (yoneda.map j))).symm
    (isAlgebraicSpace_yoneda B S hS R), ?_⟩
  exact heq ▸ MorphismProperty.RespectsIso.precomp
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)))
    (asIso (Subfunctor.toRange (yoneda.map j))).inv (yoneda.map j) hp

end AlgebraicGeometry.Space
