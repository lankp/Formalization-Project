/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatPermanence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, statements and docstrings
revised.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Surjective
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Flat.Descent

/-!
# Descent of flatness along a flat surjection

## Main results

* `AlgebraicGeometry.Space.isFlat_of_comp_of_isSurjective_of_isFlat`: if `f` is flat and surjective
  and `f ≫ g` is flat, then `g` is flat.

## References

* [Stacks Project, Tag 05VY](https://stacks.math.columbia.edu/tag/05VY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- Every étale chart of the target of a flat surjection lifts to an étale chart of the source by a
flat surjection of schemes. -/
private theorem exists_flat_surjective_chart (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hsurj : IsSurjective B S hS f)
    (hflat : IsFlat B S hS f) {U₀ : BigFppfOver B S hS} (a₀ : yoneda.obj U₀ ⟶ Y)
    (ha₀ : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a₀) :
    ∃ (U₁ : BigFppfOver B S hS) (q : yoneda.obj U₁ ⟶ X) (k : U₁ ⟶ U₀),
      (MorphismProperty.inverseImage (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf q ∧
      Flat ((BigFppfOver.toScheme B S hS).map k) ∧
      Surjective ((BigFppfOver.toScheme B S hS).map k) ∧ yoneda.map k ≫ a₀ = q ≫ f := by
  have hmul := isMultiplicative_presheaf_etale B S hS
  have hU₀ : IsAlgebraicSpace B S hS (yoneda.obj U₀) := isAlgebraicSpace_yoneda B S hS U₀
  have sq := IsPullback.of_hasPullback f a₀
  have hP : IsAlgebraicSpace B S hS (pullback f a₀) :=
    isAlgebraicSpace_pullback B S hS f a₀ hX hU₀ hY
  obtain ⟨U₁, p, hpS, hpE⟩ := hP.exists_atlas
  have hk : yoneda.map (yoneda.preimage (p ≫ pullback.snd f a₀)) = p ≫ pullback.snd f a₀ :=
    yoneda.map_preimage _
  refine ⟨U₁, p ≫ pullback.fst f a₀, yoneda.preimage (p ≫ pullback.snd f a₀),
    MorphismProperty.comp_mem _ _ _ hpE (presheaf_of_isPullback B S hS sq.flip ha₀),
    isFlat_of_isPullback B S hS sq.flip ha₀ hflat U₁ U₀ p (𝟙 _) _ hpE (hmul.id_mem _)
      (by rw [Category.comp_id, hk]),
    surjective_of_surjective_pointsMap_yoneda_map B S hS _ ?_, ?_⟩
  · rw [hk]
    exact isSurjective_comp B S hS ((surjective_iff_pointsMap_surjective_of_representable B S hS p
      (Functor.relativelyRepresentable.of_diag hP.diagonal_representable p)).1 hpS)
      (isSurjective_pullback_snd B S hS hX hY hU₀ f a₀ hsurj)
  · rw [hk, Category.assoc, Category.assoc, pullback.condition]

/-- If `f : X ⟶ Y` is a flat surjection of algebraic spaces and `f ≫ g` is flat, then `g` is flat
[Stacks Project, Tag 05VY]. -/
theorem isFlat_of_comp_of_isSurjective_of_isFlat
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (hsurj : IsSurjective B S hS f) (hflat : IsFlat B S hS f)
    (hcomp : IsFlat B S hS (f ≫ g)) :
    IsFlat B S hS g := by
  intro U₀ V₀ a₀ b₀ h₀ ha₀ hb₀ hsq
  obtain ⟨U₁, q, k, hq, hk, hks, hkq⟩ :=
    exists_flat_surjective_chart B S hS hX hY f hsurj hflat a₀ ha₀
  have h : Flat ((BigFppfOver.toScheme B S hS).map (k ≫ h₀)) :=
    hcomp U₁ V₀ q b₀ (k ≫ h₀) hq hb₀
      (by rw [Functor.map_comp, Category.assoc, hsq, ← Category.assoc, hkq, Category.assoc])
  rw [Functor.map_comp] at h
  exact flat_of_comp_of_surjective_flat ((BigFppfOver.toScheme B S hS).map k)
    ((BigFppfOver.toScheme B S hS).map h₀)

end AlgebraicGeometry.Space

end
