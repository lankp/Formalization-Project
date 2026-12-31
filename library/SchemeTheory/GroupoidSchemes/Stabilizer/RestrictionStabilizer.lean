/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Stabilizer/RestrictionStabilizer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.Stabilizer.Basic
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionGroupoid

/-!
# Stabilizers of restricted groupoid schemes

The stabilizer of the restriction of a groupoid scheme along a morphism to its object scheme is
the base change of the original stabilizer along that morphism.

## Main definitions

* `AlgebraicGeometry.restrictStabilizerIso` is the canonical identification of the restricted
  stabilizer with the base-changed stabilizer.

## Main results

* `AlgebraicGeometry.GroupoidScheme.Restriction.isPullback_stabilizerMap`: the map of stabilizers
  over the restricting morphism is cartesian.

## References

* [Stacks Project, Tag 04ML](https://stacks.math.columbia.edu/tag/04ML)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Groupoids

universe u

namespace AlgebraicGeometry

/-- The stabilizer of a restriction, as a fibre product in `Over S`, is the base change of the
stabilizer of the original groupoid along the restricting map. -/
noncomputable def restrictedStabilizerOverIso {S : Scheme.{u}}
    (G : GroupoidScheme S) {U' : Over S} (g : U' ⟶ G.objects) :
    pullback (CartesianMonoidalCategory.lift (restrictionTarget G g) (restrictionSource G g))
        (CartesianMonoidalCategory.lift (𝟙 U') (𝟙 U')) ≅
      pullback g (pullback.snd (sourceTarget G) (diagonal G)) where
  hom := pullback.lift (pullback.snd _ _)
    (pullback.lift (pullback.fst _ _ ≫ restrictionArrowsToArrows G g) (pullback.snd _ _ ≫ g)
      (comp_lift_eq_comp_diagonal
        (by rw [Category.assoc, GroupoidScheme.restriction_condition', ← Category.assoc,
          pullback_lift_diagonal_fst])
        (by rw [Category.assoc, ← GroupoidScheme.restriction_condition, ← Category.assoc,
          pullback_lift_diagonal_snd])))
    (pullback.lift_snd _ _ _).symm
  inv := pullback.lift
    (GroupoidScheme.restrictionLift G g (pullback.snd _ _ ≫ pullback.fst _ _) (pullback.fst _ _)
      (pullback.fst _ _)
      (by rw [Category.assoc, pullback_lift_diagonal_snd, pullback.condition])
      (by rw [Category.assoc, pullback_lift_diagonal_fst, pullback.condition]))
    (pullback.fst _ _)
    (comp_lift_eq_comp_diagonal (GroupoidScheme.restrictionLift_target ..)
      (GroupoidScheme.restrictionLift_source ..))
  hom_inv_id := by
    refine pullback.hom_ext (GroupoidScheme.restriction_hom_ext G g _ _ ?_ ?_ ?_) (by simp)
    · simp [pullback_lift_diagonal_snd]
    · simp [pullback_lift_diagonal_fst]
    · simp
  inv_hom_id := by
    refine pullback.hom_ext (by simp) (pullback.hom_ext (by simp) ?_)
    simp [pullback.condition]

/-- The comparison isomorphism is compatible with the projection to the new object scheme. -/
theorem restrictedStabilizerOverIso_hom_fst {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.objects) :
    (restrictedStabilizerOverIso G g).hom ≫
      pullback.fst g (pullback.snd (sourceTarget G) (diagonal G)) =
    pullback.snd
      (CartesianMonoidalCategory.lift (restrictionTarget G g) (restrictionSource G g))
      (CartesianMonoidalCategory.lift (𝟙 U') (𝟙 U')) := by
  rw [restrictedStabilizerOverIso, pullback.lift_fst]

/-- For the restriction of a groupoid scheme along `g`, the map of stabilizers over `g` is
cartesian. -/
theorem GroupoidScheme.Restriction.isPullback_stabilizerMap {S : Scheme.{u}}
    {G : GroupoidScheme S} {U' : Over S} {g : U' ⟶ G.objects}
    (H : GroupoidScheme.Restriction G g) :
    IsPullback ((stabilizer H.groupoid).hom ≫ eqToHom (congrArg Over.left H.objects_eq))
      (stabilizerMap H.hom).left g.left (stabilizer G).hom := by
  suffices h : ∀ (K : GroupoidScheme S) (F : GroupoidScheme.Hom K G) (ho : K.objects = U')
      (ha : K.arrows = restrictionArrows G g),
      K.source = eqToHom ha ≫ restrictionSource G g ≫ eqToHom ho.symm →
      K.target = eqToHom ha ≫ restrictionTarget G g ≫ eqToHom ho.symm →
      F.mapObjects = eqToHom ho ≫ g →
      F.mapArrows = eqToHom ha ≫ restrictionArrowsToArrows G g →
      IsPullback ((stabilizer K).hom ≫ eqToHom (congrArg Over.left ho))
        (stabilizerMap F).left g.left (stabilizer G).hom from
    h _ _ H.objects_eq H.arrows_eq H.source_eq H.target_eq H.mapObjects_eq H.mapArrows_eq
  rintro ⟨objects, arrows, source, target, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ F ho ha hs
    ht hFo hFa
  dsimp only at ho ha
  subst ho ha
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hs ht hFo hFa ⊢
  subst hs ht
  refine IsPullback.map (Over.forget S) (IsPullback.of_iso_pullback ⟨?_⟩
    (restrictedStabilizerOverIso G g) (restrictedStabilizerOverIso_hom_fst G g) ?_)
  · exact (congrArg _ hFo).symm.trans (stabilizerMap_snd F).symm
  · refine pullback.hom_ext ?_ ?_
    · rw [stabilizerMap_fst, hFa]
      simp [restrictedStabilizerOverIso]
    · rw [stabilizerMap_snd, hFo]
      simp [restrictedStabilizerOverIso]

/-- The stabilizer of a restricted groupoid scheme is canonically
the base change of the original stabilizer. -/
@[stacks 04ML]
noncomputable def restrictStabilizerIso {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Scheme.{u}} (g : U' ⟶ G.objects.left) :
    let U'_S : Over S := Over.mk (g ≫ G.objects.hom)
    let g' : U'_S ⟶ G.objects := Over.homMk g
    Over.mk ((stabilizer (GroupoidScheme.restrict G g').groupoid).hom ≫
      eqToHom (congrArg Over.left (GroupoidScheme.restrict G g').objects_eq)) ≅
      Over.mk (pullback.fst g (stabilizer G).hom) :=
  Over.isoMk (GroupoidScheme.restrict G _).isPullback_stabilizerMap.isoPullback
    (IsPullback.isoPullback_hom_fst _)

end AlgebraicGeometry

end
