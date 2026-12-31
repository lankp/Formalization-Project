/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PointsRepresented.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionProper

/-!
# The points of a represented presheaf are homeomorphic to the scheme

## Main definitions

* `AlgebraicGeometry.Space.pointsHomeomorphOfIso`: the homeomorphism on points of an isomorphism of
  presheaves.
* `AlgebraicGeometry.Space.schemePointsHomeomorph`: the homeomorphism from the points of the
  presheaf represented by `U` to the scheme `U`.

## Main results

* `AlgebraicGeometry.Space.isClosedMap_map_relativelyRepresentable_snd`: closedness on the points of
  a fibre product of presheaves gives closedness of the morphism of schemes representing the base
  change.

## References

* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
* [Stacks Project, Tag 03HI](https://stacks.math.columbia.edu/tag/03HI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The homeomorphism on points of an isomorphism of presheaves on the big fppf site of `S`. -/
noncomputable def pointsHomeomorphOfIso {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ≅ G) :
    points B S hS F ≃ₜ points B S hS G where
  toFun := pointsMap B S hS F e.hom
  invFun := pointsMap B S hS G e.inv
  left_inv x := by
    rw [← Function.comp_apply (f := pointsMap B S hS G e.inv), ← pointsMap_comp, e.hom_inv_id,
      pointsMap_id, id_eq]
  right_inv x := by
    rw [← Function.comp_apply (f := pointsMap B S hS F e.hom), ← pointsMap_comp, e.inv_hom_id,
      pointsMap_id, id_eq]
  continuous_toFun := continuous_pointsMap B S hS e.hom
  continuous_invFun := continuous_pointsMap B S hS e.inv

/-- The homeomorphism of an isomorphism of presheaves is the map on points of the morphism. -/
@[simp]
theorem pointsHomeomorphOfIso_apply {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ≅ G)
    (x : points B S hS F) :
    pointsHomeomorphOfIso B S hS e x = pointsMap B S hS F e.hom x := rfl

/-- The points of a represented presheaf are homeomorphic to the scheme. -/
noncomputable def schemePointsHomeomorph (U : BigFppfOver B S hS) :
    points B S hS (yoneda.obj U) ≃ₜ (BigFppfOver.toScheme B S hS).obj U :=
  (pointsEquivScheme B S hS U).toHomeomorphOfContinuousOpen
    (continuous_def.2 fun V hV ↦ (isOpen_yoneda_iff_isSchemeOpen B S hS U _).2
      ((isSchemeOpen_iff_exists_preimage B S hS U _).2 ⟨V, hV, rfl⟩))
    fun W ↦ (isOpen_pointTopology_yoneda_iff_isOpen_image B S hS U W).1

/-- The homeomorphism `schemePointsHomeomorph` is the map `pointsToScheme`. -/
@[simp]
theorem schemePointsHomeomorph_apply (U : BigFppfOver B S hS)
    (x : points B S hS (yoneda.obj U)) :
    schemePointsHomeomorph B S hS U x = pointsToScheme B S hS U x := rfl

/-- If $|h_U \times_Y X| \to |h_U|$ is closed, then the morphism of schemes representing the base
change of `f : X ⟶ Y` along `g : h_U ⟶ Y` is closed. -/
theorem isClosedMap_map_relativelyRepresentable_snd
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    (hf : yoneda.relativelyRepresentable f) {U : BigFppfOver B S hS}
    (g : yoneda.obj U ⟶ Y)
    (hclosed : IsClosedMap (pointsMap B S hS (pullback g f) (pullback.fst g f))) :
    IsClosedMap ((BigFppfOver.toScheme B S hS).map (hf.snd g)) := by
  let e : yoneda.obj (hf.pullback g) ≅ pullback g f :=
    (hf.isPullback g).isoPullback ≪≫ pullbackSymmetry f g
  have he : e.hom ≫ pullback.fst g f = yoneda.map (hf.snd g) := by
    simp only [e, Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_fst,
      IsPullback.isoPullback_hom_snd]
  have hmap : pointsMap B S hS (yoneda.obj (hf.pullback g)) (yoneda.map (hf.snd g)) =
      pointsMap B S hS (pullback g f) (pullback.fst g f) ∘
        pointsMap B S hS (yoneda.obj (hf.pullback g)) e.hom := by
    rw [← pointsMap_comp, he]
  refine (isClosedMap_pointsMap_yoneda_iff B S hS (hf.snd g)).1 ?_
  rw [hmap]
  exact hclosed.comp (pointsHomeomorphOfIso B S hS e).isClosedMap

end AlgebraicGeometry.Space

end
