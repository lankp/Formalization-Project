/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointTopologyEtaleOpen
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints

/-!
# Closed immersions of algebraic spaces on points

## Main results

* `AlgebraicGeometry.Space.preimage_range_pointsMap_of_isPullback`: in a cartesian square, the
  preimage of the image on points is the image of the base change.
* `AlgebraicGeometry.Space.isClosedImmersion_iff_isClosed_range_pointsMap`: **Stacks 04CD**, an
  immersion is a closed immersion if and only if its image on points is closed.

## References

* [Stacks Project, Tag 03H4](https://stacks.math.columbia.edu/tag/03H4)
* [Stacks Project, Tag 04CD](https://stacks.math.columbia.edu/tag/04CD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The image on points of a morphism of the site is closed if and only if the image of the
underlying morphism of schemes is. -/
theorem isClosed_range_pointsMap_yoneda_iff {U V : BigFppfOver B S hS} (h : U ⟶ V) :
    IsClosed (Set.range (pointsMap B S hS (yoneda.obj U) (yoneda.map h))) ↔
      IsClosed (Set.range ⇑((BigFppfOver.toScheme B S hS).map h)) := by
  rw [isClosed_pointTopology_yoneda_iff_isClosed_image, ← Set.image_univ,
    image_pointsToScheme_image_pointsMap, Set.image_univ,
    Set.range_eq_univ.mpr (surjective_pointsToScheme B S hS U), Set.image_univ]

variable {Z X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- In a cartesian square with sides `p' : W' ⟶ Z'` and `p : W ⟶ Z`, the preimage in `|Z'|` of the
image of `|p|` is the image of `|p'|`. -/
theorem preimage_range_pointsMap_of_isPullback {W W' Z Z' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {c : W' ⟶ W} {p' : W' ⟶ Z'} {p : W ⟶ Z} {h : Z' ⟶ Z} (sq : IsPullback c p' p h) :
    pointsMap B S hS Z' h ⁻¹' Set.range (pointsMap B S hS W p) =
      Set.range (pointsMap B S hS W' p') := by
  rw [← Set.image_univ (f := pointsMap B S hS W p),
    preimage_image_pointsMap_of_isPullback B S hS sq Set.univ, Set.preimage_univ, Set.image_univ]

/-- The case of `preimage_range_pointsMap_of_isPullback` for the chosen base change of a
representable morphism. -/
theorem preimage_range_pointsMap_eq_range_pointsMap_snd {i : Z ⟶ X}
    (hrep : yoneda.relativelyRepresentable i) {A : BigFppfOver B S hS}
    (g : yoneda.obj A ⟶ X) :
    pointsMap B S hS (yoneda.obj A) g ⁻¹' Set.range (pointsMap B S hS Z i) =
      Set.range (pointsMap B S hS (yoneda.obj (hrep.pullback g))
        (yoneda.map (hrep.snd g))) :=
  preimage_range_pointsMap_of_isPullback B S hS (hrep.isPullback g)

/-- The preimage under `|g|` of the image of a representable `i` is closed if and only if the image
of the base change of `i` along `g` is. -/
private theorem isClosed_preimage_range_pointsMap_iff {i : Z ⟶ X}
    (hrep : yoneda.relativelyRepresentable i) {A : BigFppfOver B S hS} (g : yoneda.obj A ⟶ X) :
    IsClosed (pointsMap B S hS (yoneda.obj A) g ⁻¹' Set.range (pointsMap B S hS Z i)) ↔
      IsClosed (Set.range ⇑((BigFppfOver.toScheme B S hS).map (hrep.snd g))) := by
  rw [preimage_range_pointsMap_eq_range_pointsMap_snd B S hS hrep g,
    isClosed_range_pointsMap_yoneda_iff B S hS]

/-- **Stacks 04CD**, first direction. The image on points of a closed immersion into an algebraic
space is closed. -/
theorem isClosed_range_pointsMap_of_isClosedImmersion (hX : IsAlgebraicSpace B S hS X)
    (i : Z ⟶ X) (hi : IsClosedImmersion B S hS i) :
    IsClosed (Set.range (pointsMap B S hS Z i)) := by
  obtain ⟨U, a, haSurj, haEtale⟩ := hX.exists_atlas
  have hsurj : Function.Surjective (pointsMap B S hS (yoneda.obj U) a) :=
    (presheafSurjective_iff_isSurjective_yoneda B S hS X hX U a).mp haSurj
  have hq := isQuotientMap_pointsMap_of_presheafEtale B S hS a haEtale hsurj
  rw [← hq.isCoinducing.isClosed_preimage, isClosed_preimage_range_pointsMap_iff B S hS hi.rep a]
  exact (_root_.AlgebraicGeometry.IsClosedImmersion.iff_isPreimmersion.mp (hi.property_snd a)).2

/-- **Stacks 04CD**, second direction. An immersion with closed image on points is a closed
immersion. -/
theorem isClosedImmersion_of_isClosed_range_pointsMap (i : Z ⟶ X)
    (hi : IsImmersion B S hS i)
    (hclosed : IsClosed (Set.range (pointsMap B S hS Z i))) :
    IsClosedImmersion B S hS i := by
  have hRI : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage _ _
  refine MorphismProperty.relative_of_snd hi.rep fun {A} g ↦ ?_
  have himm : _root_.AlgebraicGeometry.IsImmersion
      ((BigFppfOver.toScheme B S hS).map (hi.rep.snd g)) := hi.property_snd g
  have hcl := (isClosed_preimage_range_pointsMap_iff B S hS hi.rep g).mp
    (hclosed.preimage (continuous_pointsMap B S hS g))
  change _root_.AlgebraicGeometry.IsClosedImmersion _
  exact _root_.AlgebraicGeometry.IsClosedImmersion.of_isPreimmersion _ hcl

/-- **Stacks 04CD.** An immersion of algebraic spaces is a closed immersion if and only if its image
on points is closed. -/
@[stacks 04CD "closed immersion criterion"]
theorem isClosedImmersion_iff_isClosed_range_pointsMap (hX : IsAlgebraicSpace B S hS X)
    (i : Z ⟶ X) (hi : IsImmersion B S hS i) :
    IsClosedImmersion B S hS i ↔ IsClosed (Set.range (pointsMap B S hS Z i)) :=
  ⟨isClosed_range_pointsMap_of_isClosedImmersion B S hS hX i,
    isClosedImmersion_of_isClosed_range_pointsMap B S hS i hi⟩

end AlgebraicGeometry.Space

end
