/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionProper.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperClosedImmersion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints

/-!
# Closed immersions of algebraic spaces on points

## Main results

* `AlgebraicGeometry.Space.isClosedMorphism_of_isClosedImmersion`: a closed immersion is closed on
  points.
* `AlgebraicGeometry.Space.isClosedImmersion_isStableUnderBaseChange`: being a closed immersion is
  stable under base change.
* `AlgebraicGeometry.Space.isQuasiCompactSpace_of_isClosedImmersion`: the source of a closed
  immersion into a quasi-compact algebraic space is quasi-compact.

## References

* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
* [Stacks Project, Tag 01W5](https://stacks.math.columbia.edu/tag/01W5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Closed sets of points of a represented presheaf -/

/-- The image in the scheme of a closed set of points of a represented presheaf is closed. -/
theorem isClosed_image_pointsToScheme (U : BigFppfOver B S hS)
    {W : Set (points B S hS (yoneda.obj U))}
    (hW : @IsClosed _ (pointTopology B S hS (yoneda.obj U)) W) :
    IsClosed (pointsToScheme B S hS U '' W) :=
  (isClosed_pointTopology_yoneda_iff_isClosed_image B S hS U W).1 hW

/-! ### Closed immersions -/

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Being a closed immersion of presheaves on the big fppf site of `S` is stable under base change.
-/
theorem isClosedImmersion_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) :=
  MorphismProperty.relative_isStableUnderBaseChange _

/-! ### Quasi-compactness and closedness on points -/

/-- The source of a closed immersion into a quasi-compact algebraic space over `S` is quasi-compact.
-/
theorem isQuasiCompactSpace_of_isClosedImmersion
    (hY : IsQuasiCompactSpace B S hS Y) (f : X ⟶ Y) (hf : IsClosedImmersion B S hS f) :
    IsQuasiCompactSpace B S hS X := by
  obtain ⟨V, a, _, hasurj, haetale⟩ := hY
  have sq : IsPullback (hf.1.fst a) (yoneda.map (hf.1.snd a)) f a := hf.1.isPullback a
  have hci : AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (hf.1.snd a)) :=
    hf.2 a (hf.1.fst a) (hf.1.snd a) sq
  have hsurj : MorphismProperty.IsStableUnderBaseChange
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have hetale : MorphismProperty.IsStableUnderBaseChange
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) :=
    MorphismProperty.relative_isStableUnderBaseChange _
  refine ⟨hf.1.pullback a, hf.1.fst a, hci.isClosedEmbedding.compactSpace,
    hsurj.of_isPullback sq.flip hasurj, ?_⟩
  exact (isEtale_iff_presheaf_of_yoneda B S hS _).2
    (hetale.of_isPullback sq.flip ((isEtale_iff_presheaf_of_yoneda B S hS a).1 haetale))

/-- A closed immersion of algebraic spaces over `S` is closed on points. -/
theorem isClosedMorphism_of_isClosedImmersion (_hX : IsAlgebraicSpace B S hS X)
    (_hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsClosedImmersion B S hS f) :
    IsClosedMorphism B S hS f :=
  isClosedMap_pointsMap_of_presheafIsClosedMap B S hS f
    (MorphismProperty.relative_monotone (fun _ _ _ h ↦
      (show AlgebraicGeometry.IsClosedImmersion _ from h).isClosedEmbedding.isClosedMap) f hf)

end AlgebraicGeometry.Space

end
