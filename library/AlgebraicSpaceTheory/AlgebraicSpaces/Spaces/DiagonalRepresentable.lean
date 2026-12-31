/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DiagonalRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# The relative diagonal of a representable morphism

Let `a : F ⟶ G` be a representable morphism of presheaves on the big fppf site of a scheme `S`.
Then the relative diagonal `F ⟶ F ×[G] F` is representable.

## Main results

* `CategoryTheory.Functor.relativelyRepresentable.hasOfPostcompProperty`: if `v` and `u ≫ v` are
  relatively representable along a fully faithful functor that preserves fibre products, then so is
  `u`.
* `CategoryTheory.Functor.relativelyRepresentable.diagonal`: the relative diagonal of a relatively
  representable morphism is relatively representable.
* `AlgebraicGeometry.Space.relativelyRepresentable_diagonal_of_representable`: the case of
  presheaves on the big fppf site.

## References

* [Stacks Project, Tag 05L9](https://stacks.math.columbia.edu/tag/05L9)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂ u

namespace CategoryTheory.Functor.relativelyRepresentable

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D)

/-- Let `C` have fibre products and let `F : C ⥤ D` be fully faithful and preserve them.  If
`v : Y ⟶ Z` and `u ≫ v` are relatively representable along `F`, then so is `u : X ⟶ Y`. -/
instance hasOfPostcompProperty [F.Full] [F.Faithful] [HasPullbacks C]
    [PreservesLimitsOfShape WalkingCospan F] :
    F.relativelyRepresentable.HasOfPostcompProperty F.relativelyRepresentable where
  of_postcomp u v hv huv a k := by
    have hw : (huv.fst (k ≫ v) ≫ u) ≫ v = F.map (huv.snd (k ≫ v)) ≫ k ≫ v := by
      rw [Category.assoc]; exact huv.w (k ≫ v)
    have hk : k ≫ v = F.map (𝟙 a) ≫ k ≫ v := by simp
    set w := hv.lift (huv.fst (k ≫ v) ≫ u) (huv.snd (k ≫ v)) hw
    set σ := hv.lift k (𝟙 a) hk
    have hwfst : F.map w ≫ hv.fst (k ≫ v) = huv.fst (k ≫ v) ≫ u := hv.lift_fst _ _ _
    have hwsnd : w ≫ hv.snd (k ≫ v) = huv.snd (k ≫ v) := hv.lift_snd _ _ _
    have hσfst : F.map σ ≫ hv.fst (k ≫ v) = k := hv.lift_fst _ _ _
    have hbot : IsPullback (huv.fst (k ≫ v)) (F.map w) u (hv.fst (k ≫ v)) :=
      IsPullback.of_bot (by rw [← F.map_comp, hwsnd]; exact huv.isPullback (k ≫ v))
        hwfst.symm (hv.isPullback (k ≫ v))
    have htop : IsPullback (F.map (pullback.fst w σ)) (F.map (pullback.snd w σ))
        (F.map w) (F.map σ) :=
      F.map_isPullback (IsPullback.of_hasPullback w σ)
    refine ⟨Limits.pullback w σ, pullback.snd w σ,
      F.map (pullback.fst w σ) ≫ huv.fst (k ≫ v), ?_⟩
    have := htop.paste_horiz hbot
    rwa [hσfst] at this

/-- The relative diagonal of a relatively representable morphism is relatively
representable. -/
theorem diagonal [F.Full] [F.Faithful] [HasPullbacks C] [HasPullbacks D]
    [PreservesLimitsOfShape WalkingCospan F] {X Y : D} {f : X ⟶ Y}
    (hf : F.relativelyRepresentable f) :
    F.relativelyRepresentable (pullback.diagonal f) :=
  MorphismProperty.diagonal_iff.mp
    ((MorphismProperty.hasOfPostcompProperty_iff_le_diagonal (P := F.relativelyRepresentable)
      (Q := F.relativelyRepresentable)).mp inferInstance f hf)

end CategoryTheory.Functor.relativelyRepresentable

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The relative diagonal of a representable morphism of presheaves on the big fppf site of `S` is
representable. -/
@[stacks 05L9]
theorem relativelyRepresentable_diagonal_of_representable
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (a : F ⟶ G)
    (ha : yoneda.relativelyRepresentable a) :
    yoneda.relativelyRepresentable (pullback.diagonal a) :=
  ha.diagonal

end AlgebraicGeometry.Space
