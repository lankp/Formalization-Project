/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/OpenImmersionSubspaceImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Topology.Dimension.SpecializingSurjection

/-!
# Images of open subspaces under an open immersion

An open immersion of algebraic spaces maps an open subspace isomorphically to its image. If the open
subspace is a scheme, then so is its image.

## References

* [Stacks Project, Tag 03XW](https://stacks.math.columbia.edu/tag/03XW)
* [Stacks Project, Tag 025G](https://stacks.math.columbia.edu/tag/025G)
* [Stacks Project, Tag 03MD](https://stacks.math.columbia.edu/tag/03MD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The open immersions of presheaves contain the identities and are stable under composition. -/
theorem isMultiplicative_presheaf_isOpenImmersion :
    MorphismProperty.IsMultiplicative
      ((MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf) := by
  exact MorphismProperty.relative_isMultiplicative _

variable {Y X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `g : Y ⟶ X` be an open immersion and `V` an open subspace of `Y`. The map from `V` to its
image in `X` is an isomorphism. -/
theorem isIso_lift_range_pointsMap_of_isOpenImmersion
    {g : Y ⟶ X} (hg : IsOpenImmersion B S hS g)
    {V : Subfunctor Y} (hV : IsOpenSubspace B S hS V) :
    IsIso (Subfunctor.lift (V.ι ≫ g)
      (range_le_openSubspaceOfPoints_range_pointsMap (V.ι ≫ g))) := by
  have hmul := isMultiplicative_presheaf_isOpenImmersion B S hS
  set U := openSubspaceOfPoints B S hS X
    (Set.range (pointsMap B S hS V.toFunctor (V.ι ≫ g))) with hUdef
  set j := Subfunctor.lift (V.ι ≫ g)
    (range_le_openSubspaceOfPoints_range_pointsMap (V.ι ≫ g)) with hjdef
  have hj : j ≫ U.ι = V.ι ≫ g := Subfunctor.lift_ι _ _
  have hVg : IsOpenImmersion B S hS (V.ι ≫ g) :=
    MorphismProperty.comp_mem _ V.ι g hV.2 hg
  have hjoi : IsOpenImmersion B S hS j :=
    MorphismProperty.presheaf_of_comp_mono _ (f := j) (m := U.ι) (hj ▸ hVg)
  have hιinj : Function.Injective (pointsMap B S hS U.toFunctor U.ι) :=
    pointsMap_injective_of_mono B S hS U.ι
  have hsurj : IsSurjective B S hS j := by
    intro y
    have hmem : pointsMap B S hS U.toFunctor U.ι y ∈
        Set.range (pointsMap B S hS V.toFunctor (V.ι ≫ g)) := by
      rw [← range_pointsMap_ι_openSubspaceOfPoints B S hS
        (Set.range (pointsMap B S hS V.toFunctor (V.ι ≫ g)))]
      exact ⟨y, rfl⟩
    obtain ⟨v, hv⟩ := hmem
    refine ⟨v, hιinj ?_⟩
    rw [← pointsMap_comp_apply, hj]
    exact hv
  exact isIso_of_presheaf_isOpenImmersion_of_presheafSurjective B S hS j hjoi
    (presheafSurjective_of_isSurjective B S hS j hjoi.rep hsurj)

/-- Let `g : Y ⟶ X` be an open immersion and `V` an open subspace of `Y` that is a scheme. The image
of `V` in `X` is a scheme. -/
theorem isRepresentable_openSubspaceOfPoints_range_comp_of_isOpenImmersion
    {g : Y ⟶ X} (hg : IsOpenImmersion B S hS g)
    {V : Subfunctor Y} (hV : IsOpenSubspace B S hS V)
    (hVrep : V.toFunctor.IsRepresentable) :
    (openSubspaceOfPoints B S hS X
      (Set.range (pointsMap B S hS V.toFunctor (V.ι ≫ g)))).toFunctor.IsRepresentable :=
  have _ := hVrep
  have _ := isIso_lift_range_pointsMap_of_isOpenImmersion B S hS hg hV
  isRepresentable_of_natIso V.toFunctor
    (asIso (Subfunctor.lift (V.ι ≫ g)
      (range_le_openSubspaceOfPoints_range_pointsMap (V.ι ≫ g))))

end AlgebraicGeometry.Space

end
