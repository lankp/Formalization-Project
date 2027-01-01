/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmoothTfae.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothMorphismProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartCriteria

/-!
# Characterizations of smooth morphisms

## Main results

* `AlgebraicGeometry.Space.isSmooth_tfae`: the equivalent conditions for a morphism to be smooth, by
  base changes to schemes and by étale charts ([Stacks, Tag 03ZF]).

## References

* [Stacks Project, Tag 03ZF](https://stacks.math.columbia.edu/tag/03ZF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- **Stacks 03ZF.** Equivalent conditions on a morphism `f : X ⟶ Y` of algebraic spaces: it is
smooth; it is smooth at every point; its base change along every morphism from a scheme, or from an
affine scheme, is smooth; its base change along some surjective étale chart of `Y` is smooth; its
composite with some surjective étale chart of `X` is smooth; it is smooth on every étale chart, or
on some surjective étale chart; it is smooth on Zariski coverings of the target and the source. -/
@[stacks 03ZF]
theorem isSmooth_tfae
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) :
    List.TFAE [
      IsSmooth B S hS f,
      (∀ x : points B S hS X, IsSmoothAt B S hS f x),
      (∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ Y),
        IsSmooth B S hS (pullback.snd f g)),
      (∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ Y),
        IsAffine ((BigFppfOver.toScheme B S hS).obj Z) →
          IsSmooth B S hS (pullback.snd f g)),
      (∃ (V : BigFppfOver B S hS) (g : yoneda.obj V ⟶ Y),
        (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf g ∧
        (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf g ∧
        IsSmooth B S hS (pullback.snd f g)),
      (∃ (U : BigFppfOver B S hS) (p : yoneda.obj U ⟶ X),
        (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf p ∧
        (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf p ∧
        IsSmooth B S hS (p ≫ f)),
      HoldsOnEveryEtaleChart B S hS
        (@Smooth.{u} : MorphismProperty Scheme.{u}) f,
      HoldsOnSurjectiveEtaleChart B S hS
        (@Smooth.{u} : MorphismProperty Scheme.{u}) f,
      (∃ (I : Type u) (V : I → Subfunctor Y),
        IsZariskiCover B S hS I V ∧
        ∀ i, ∃ (J : Type u)
          (U : J → Subfunctor (pullback f (V i).ι)),
          IsZariskiCover B S hS J U ∧
          ∀ j, IsSmooth B S hS
            ((U j).ι ≫ pullback.snd f (V i).ι))
    ] := by
  have hgen := holdsOnEveryEtaleChart_tfae B S hS (@Smooth.{u})
    Smooth.isEtaleLocalOnSourceAndTarget inferInstance inferInstance
    (fun _ hg ↦ have := hg; inferInstance) hX hY f
  have hs {Z : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ Y) :
      IsSmooth B S hS (pullback.fst g f) ↔ IsSmooth B S hS (pullback.snd f g) :=
    holdsOnEveryEtaleChart_pullback_fst_iff_snd g f
  tfae_have 1 ↔ 2 := hgen.out 1 2
  tfae_have 1 ↔ 3 := (hgen.out 1 3).trans (forall₂_congr fun _ g ↦ hs g)
  tfae_have 1 ↔ 4 := (hgen.out 1 4).trans (forall₃_congr fun _ g _ ↦ hs g)
  tfae_have 1 ↔ 5 := (hgen.out 1 5).trans (exists₂_congr fun V g ↦
    and_congr (presheafSurjective_iff_isSurjective_yoneda B S hS Y hY V g).symm
      (and_congr (isEtale_iff_presheaf_of_yoneda B S hS g) (hs g)))
  tfae_have 1 ↔ 6 := (hgen.out 1 6).trans (exists₂_congr fun U p ↦
    and_congr (presheafSurjective_iff_isSurjective_yoneda B S hS X hX U p).symm
      (and_congr_left' (isEtale_iff_presheaf_of_yoneda B S hS p)))
  tfae_have 1 ↔ 7 := Iff.rfl
  tfae_have 1 ↔ 8 := holdsOnEveryEtaleChart_iff_surjectiveChart B S hS _
    Smooth.isEtaleLocalOnSourceAndTarget hX hY f
  have h₁₉ := hgen.out 1 9
  tfae_have 1 ↔ 9 := h₁₉.trans
    ⟨fun ⟨I, V, J, U, hV, hU, h⟩ ↦ ⟨I, V, hV, fun i ↦ ⟨J i, U i, hU i, h i⟩⟩,
      fun ⟨I, V, hV, h⟩ ↦ by
        choose J U hU hs using h
        exact ⟨I, V, J, U, hV, hU, hs⟩⟩
  tfae_finish

end AlgebraicGeometry.Space

end
