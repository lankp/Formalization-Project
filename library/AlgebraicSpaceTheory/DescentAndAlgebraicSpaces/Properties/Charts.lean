/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/Properties/Charts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Lifting an étale chart along a morphism of algebraic spaces

## Main results

* `AlgebraicGeometry.Space.exists_etale_chart_square_over`: an étale chart of the target of a
  morphism `f` of algebraic spaces lifts to an étale chart of the source; the morphism of charts is
  surjective if `f` is.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- Let `f : X ⟶ Y` be a morphism of algebraic spaces over `S` and `b : V ⟶ Y` an étale chart.
There are an étale chart `a : U ⟶ X` and a morphism `h : U ⟶ V` with `h ≫ b = a ≫ f`. If `b` is
surjective, then so is `a`; if `f` is surjective, then so is `h`. -/
theorem exists_etale_chart_square_over
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (V : BigFppfOver B S hS) (b : yoneda.obj V ⟶ Y)
    (hbE : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b) :
    ∃ (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ X) (h : U ⟶ V),
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf a ∧
      yoneda.map h ≫ b = a ≫ f ∧
      ((MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf b →
        (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf a) ∧
      (IsSurjective B S hS f → Surjective ((BigFppfOver.toScheme B S hS).map h)) := by
  have hV := isAlgebraicSpace_yoneda B S hS V
  have hW := isAlgebraicSpace_pullback B S hS f b hX hV hY
  have sq := AlgebraicSpaces.isPullback_fiberProduct B S hS
    (ObjectProperty.homMk f : (⟨X, hX⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩)
    (ObjectProperty.homMk b : (⟨yoneda.obj V, hV⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩)
  obtain ⟨U, c, hcS, hcE⟩ := hW.exists_atlas
  have hh : yoneda.map (yoneda.preimage (c ≫ pullback.snd f b)) = c ≫ pullback.snd f b :=
    yoneda.map_preimage _
  refine ⟨U, c ≫ pullback.fst f b, yoneda.preimage (c ≫ pullback.snd f b),
    (isEtale_iff_presheaf_of_yoneda B S hS _).1 (isEtale_comp B S hS
      ((isEtale_iff_presheaf_of_yoneda B S hS c).2 hcE)
      (isEtale_of_isPullback B S hS _ _ _ _ sq.flip
        ((isEtale_iff_presheaf_of_yoneda B S hS b).2 hbE))), ?_, fun hbS ↦ ?_, fun hfS ↦ ?_⟩
  · rw [hh, Category.assoc, Category.assoc, pullback.condition]
  · exact (presheafSurjective_iff_isSurjective_yoneda B S hS _ hX U _).2 (isSurjective_comp B S hS
      ((presheafSurjective_iff_isSurjective_yoneda B S hS _ hW U c).1 hcS)
      (isSurjective_of_isPullback B S hS sq.flip
        ((presheafSurjective_iff_isSurjective_yoneda B S hS _ hY V b).1 hbS)))
  · have : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).IsStableUnderBaseChange :=
      inverseImage_isStableUnderBaseChange B S hS inferInstance
    refine MorphismProperty.of_relative_map (P := MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))
      (F := yoneda) ?_
    rw [hh]
    exact (presheafSurjective_iff_isSurjective_yoneda B S hS _ hV U _).2 (isSurjective_comp B S hS
      ((presheafSurjective_iff_isSurjective_yoneda B S hS _ hW U c).1 hcS)
      (isSurjective_of_isPullback B S hS sq hfS))

end AlgebraicGeometry.Space

end
