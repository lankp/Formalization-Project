/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeDiagonal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic

/-!
# The relative diagonal of a morphism of algebraic spaces

The relative diagonal `F ⟶ F ×[G] F` is a base change of the absolute diagonal `F ⟶ F × F`, so it
inherits every property stable under base change.

## Main results

* `AlgebraicGeometry.isPullback_pullbackDiagonal_diag`: the cartesian square.
* `AlgebraicGeometry.presheaf_pullbackDiagonal_of_diag`: a property of the absolute diagonal passes
  to the relative diagonal.
* `AlgebraicGeometry.relativelyRepresentable_pullbackDiagonal`: the relative diagonal is
  representable.

## References

* [Stacks Project, Tag 03HK](https://stacks.math.columbia.edu/tag/03HK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u v₁ u₁

namespace CategoryTheory

namespace Limits.pullback

/-- The relative diagonal of `g` is the base change of the relative diagonal of `g ≫ f` along
`CategoryTheory.Limits.pullback.mapDesc`. -/
theorem diagonal_comp_isPullback {C : Type u} [Category.{v} C] [HasPullbacks C]
    {Z Y X : C} (g : Z ⟶ Y) (f : Y ⟶ X) :
    IsPullback (𝟙 Z) (pullback.diagonal g) (pullback.diagonal (g ≫ f))
      (pullback.mapDesc g g f) := by
  have h₁ : pullback.mapDesc g g f ≫ pullback.fst (g ≫ f) (g ≫ f) = pullback.fst g g := by
    simp [pullback.mapDesc]
  have h₂ : pullback.mapDesc g g f ≫ pullback.snd (g ≫ f) (g ≫ f) = pullback.snd g g := by
    simp [pullback.mapDesc]
  have : Mono (pullback.mapDesc g g f) := ⟨fun a b h ↦ pullback.hom_ext
    (by simpa [h₁] using congrArg (· ≫ pullback.fst (g ≫ f) (g ≫ f)) h)
    (by simpa [h₂] using congrArg (· ≫ pullback.snd (g ≫ f) (g ≫ f)) h)⟩
  exact .of_horiz_isIso_mono ⟨pullback.hom_ext (by simp [h₁]) (by simp [h₂])⟩

/-- A functor which preserves fibre products maps the relative diagonal of `f` to the relative
diagonal of the image of `f`. -/
theorem map_diagonal_comp_iso_hom {C : Type u} [Category.{v} C] [HasPullbacks C]
    {D : Type u₁} [Category.{v₁} D] [HasPullbacks D] (F : C ⥤ D)
    [PreservesLimitsOfShape WalkingCospan F] {X Y : C} (f : X ⟶ Y) :
    F.map (pullback.diagonal f) ≫ (PreservesPullback.iso F f f).hom =
      pullback.diagonal (F.map f) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, PreservesPullback.iso_hom_fst, ← F.map_comp,
      pullback.diagonal_fst, F.map_id]
  · simp only [Category.assoc, PreservesPullback.iso_hom_snd, ← F.map_comp,
      pullback.diagonal_snd, F.map_id]

end Limits.pullback

end CategoryTheory

namespace AlgebraicGeometry

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The relative diagonal of `f : F ⟶ G` is the base change of the absolute diagonal of `F` along `F
×[G] F ⟶ F × F`. -/
theorem isPullback_pullbackDiagonal_diag (f : F ⟶ G) :
    IsPullback (𝟙 F) (pullback.diagonal f) (Limits.diag F)
      (prod.lift (pullback.fst f f) (pullback.snd f f)) := by
  have hd : pullback.diagonal f ≫ prod.lift (pullback.fst f f) (pullback.snd f f) =
      Limits.diag F := by ext <;> simp
  refine ⟨⟨hd.symm⟩, ⟨PullbackCone.IsLimit.mk hd.symm (fun s ↦ s.fst) (fun s ↦ by simp)
    (fun s ↦ ?_) (fun s m hm₁ _ ↦ by simpa using hm₁)⟩⟩
  refine pullback.hom_ext ?_ ?_
  · simpa using congrArg (fun k ↦ k ≫ Limits.prod.fst) s.condition
  · simpa using congrArg (fun k ↦ k ≫ Limits.prod.snd) s.condition

/-- A relatively representable property of the absolute diagonal of `F` holds for the relative
diagonal of every morphism out of `F`. -/
theorem presheaf_pullbackDiagonal_of_diag (f : F ⟶ G)
    (P : MorphismProperty (BigFppfOver B S hS)) (hP : P.presheaf (Limits.diag F)) :
    P.presheaf (pullback.diagonal f) :=
  (MorphismProperty.relative_isStableUnderBaseChange P).of_isPullback
    (isPullback_pullbackDiagonal_diag B S hS f) hP

/-- **Stacks 03HK, (1).** The relative diagonal of a morphism out of an algebraic space over `S` is
representable. The target is any presheaf. -/
@[stacks 03HK "part (1)"]
theorem relativelyRepresentable_pullbackDiagonal (f : F ⟶ G)
    (hF : IsAlgebraicSpace B S hS F) :
    yoneda.relativelyRepresentable (pullback.diagonal f) :=
  (Functor.relativelyRepresentable.isStableUnderBaseChange yoneda).of_isPullback
    (isPullback_pullbackDiagonal_diag B S hS f) hF.diagonal_representable

end AlgebraicGeometry

end
