/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ZariskiCoveringAffineCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.CoproductSummands
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ImageOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralUniversallyClosed
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClopenPointSetDecomposition
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory

/-!
# The image of an étale morphism as an open subspace

Let `f : U ⟶ X` be an étale morphism of algebraic spaces. The image of `|U|` in `|X|` is the set of
points of an open subspace `X'` of `X`, and `f` factors through a surjective étale morphism `U ⟶ X'`
(Stacks 06NF).

## Main results

* `AlgebraicGeometry.Space.isOpenSubspace_etale_surjective_lift_openSubspaceOfPoints_range`: the
  statement for algebraic spaces.
* `AlgebraicGeometry.Space.isOpenSubspace_etale_surjective_lift_openSubspaceOfPoints_range_yoneda`:
  the statement for a scheme `U`.

## References

* [Stacks Project, Tag 03FX](https://stacks.math.columbia.edu/tag/03FX)
* [Stacks Project, Tag 03FY](https://stacks.math.columbia.edu/tag/03FY)
* [Stacks Project, Tag 02YY](https://stacks.math.columbia.edu/tag/02YY)
* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
* [Stacks Project, Tag 03H5](https://stacks.math.columbia.edu/tag/03H5)
* [Stacks Project, Tag 03IR](https://stacks.math.columbia.edu/tag/03IR)
* [Stacks Project, Tag 03ME](https://stacks.math.columbia.edu/tag/03ME)
* [Stacks Project, Tag 03W7](https://stacks.math.columbia.edu/tag/03W7)
* [Stacks Project, Tag 06NF](https://stacks.math.columbia.edu/tag/06NF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The open subspace swept out by an étale morphism -/

/-- Let `g : A ⟶ F` be an étale morphism of algebraic spaces. The subspace of `F` with the points of
the image of `|A|` is open, and `g` factors through it by an étale morphism that is surjective on
points. -/
theorem isOpenSubspace_etale_surjective_lift_openSubspaceOfPoints_range
    {A F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hA : IsAlgebraicSpace B S hS A)
    (hF : IsAlgebraicSpace B S hS F) (g : A ⟶ F)
    (hg : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf g) :
    IsOpenSubspace B S hS
        (openSubspaceOfPoints B S hS F (Set.range (pointsMap B S hS A g))) ∧
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf
        (Subfunctor.lift g (range_le_openSubspaceOfPoints_range_pointsMap g)) ∧
      Function.Surjective (pointsMap B S hS A
        (Subfunctor.lift g (range_le_openSubspaceOfPoints_range_pointsMap g))) := by
  have : MorphismProperty.RespectsIso (@Etale.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
      (P := (@Etale.{u} : MorphismProperty Scheme.{u}))
  have : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage _ _
  refine ⟨isOpenSubspace_openSubspaceOfPoints B S hS hF _
      (isOpen_range_pointsMap_of_isEtale B S hS g hA hF
        (isEtale_of_presheaf_etale B S hS hg)),
    MorphismProperty.presheaf_of_comp_mono _
      (m := (openSubspaceOfPoints B S hS F (Set.range (pointsMap B S hS A g))).ι) hg,
    isSurjective_lift_openSubspaceOfPoints_range B S hS g⟩

/-- Let `f : U ⟶ X` be an étale morphism from a scheme to an algebraic space. The subspace `X'` of
`X` with the points of the image of `|U|` is open, and `f` factors through `X'` by a surjective
étale morphism (Stacks 06NF, first sentence). The presentation `X' = U/R` with `R = U ×_X U` is not
part of this statement. -/
@[stacks 06NF "factorisation: induced morphism, factorization, surjective, étale"]
theorem isOpenSubspace_etale_surjective_lift_openSubspaceOfPoints_range_yoneda
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (U : BigFppfOver B S hS) (f : yoneda.obj U ⟶ X)
    (hf : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f) :
    IsOpenSubspace B S hS
        (openSubspaceOfPoints B S hS X
          (Set.range (pointsMap B S hS (yoneda.obj U) f))) ∧
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf
        (Subfunctor.lift f (range_le_openSubspaceOfPoints_range_pointsMap f)) ∧
      Function.Surjective (pointsMap B S hS (yoneda.obj U)
        (Subfunctor.lift f (range_le_openSubspaceOfPoints_range_pointsMap f))) ∧
      (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf
        (Subfunctor.lift f (range_le_openSubspaceOfPoints_range_pointsMap f)) :=
  have h := isOpenSubspace_etale_surjective_lift_openSubspaceOfPoints_range B S hS
    (isAlgebraicSpace_yoneda B S hS U) hX f hf
  ⟨h.1, h.2.1, h.2.2,
    (presheafSurjective_iff_isSurjective_yoneda B S hS _ h.1.1 U _).mpr h.2.2⟩

end AlgebraicGeometry.Space
