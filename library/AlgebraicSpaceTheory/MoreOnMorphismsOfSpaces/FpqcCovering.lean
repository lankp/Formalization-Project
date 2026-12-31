/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatSurjectiveMonomorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact

/-!
# Quasi-compact flat surjective morphisms are fpqc coverings

## Main results

* `isFpqcCovering_of_isQuasiCompact_of_isFlat_of_isSurjective`: a quasi-compact, flat and surjective
  morphism of algebraic spaces is an fpqc covering.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 03MQ
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `p : P ⟶ V` be a flat and surjective morphism from a quasi-compact algebraic space to a
scheme.  There is an affine scheme `U` with a morphism to `P` such that `U ⟶ V` is flat and
surjective. -/
private theorem exists_affine_flat_surjective {P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hP : IsAlgebraicSpace B S hS P) (hqc : IsQuasiCompactSpace B S hS P) {V : BigFppfOver B S hS}
    (p : P ⟶ yoneda.obj V) (hf : IsFlat B S hS p) (hs : IsSurjective B S hS p) :
    ∃ (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ P) (b : U ⟶ V), yoneda.map b = a ≫ p ∧
      IsAffine ((BigFppfOver.toScheme B S hS).obj U) ∧
      Flat ((BigFppfOver.toScheme B S hS).map b) ∧
      Surjective ((BigFppfOver.toScheme B S hS).map b) := by
  have hV := isAlgebraicSpace_yoneda B S hS V
  obtain ⟨U, a, hU, has, ha⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS P hP).mp hqc
  obtain ⟨b, hb⟩ := yoneda.map_surjective (a ≫ p)
  refine ⟨U, a, b, hb, hU, ?_, ?_⟩
  · have h : IsFlat B S hS (yoneda.map b) := hb ▸ isFlat_comp_of_etale_chart B S hS hP hV a
      ((isEtale_iff_presheaf_of_yoneda B S hS a).1 ha) p hf
    exact h U V (𝟙 _) (𝟙 _) b (presheaf_etale_id B S hS U) (presheaf_etale_id B S hS V) (by simp)
  · refine MorphismProperty.of_relative_map (P := MorphismProperty.inverseImage
      (@Surjective.{u}) (BigFppfOver.toScheme B S hS)) (F := yoneda)
      ((presheafSurjective_iff_isSurjective_yoneda B S hS _ hV U (yoneda.map b)).2 fun z ↦ ?_)
    obtain ⟨y, rfl⟩ := hs z
    obtain ⟨x, rfl⟩ := isSurjective_of_presheafSurjective B S hS a has y
    exact ⟨x, by rw [hb, pointsMap_comp_apply]⟩

/-- A quasi-compact, flat and surjective morphism of algebraic spaces is an fpqc covering. -/
theorem isFpqcCovering_of_isQuasiCompact_of_isFlat_of_isSurjective {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) {I : Type v} [Nonempty I] (hqc : IsQuasiCompact B S hS f.hom)
    (hflat : IsFlat B S hS f.hom) (hsurj : IsSurjective B S hS f.hom) :
    IsFpqcCovering B S hS fun _ : I ↦ f.hom := by
  refine ⟨fun _ ↦ hflat, fun T h ↦ ?_⟩
  let V : BigFppfOver B S hS := (BigAffineFppf.inclusion B S hS).obj T
  have hV := isAlgebraicSpace_yoneda B S hS V
  have hP := isAlgebraicSpace_pullback B S hS h f.hom hV X.2 Y.2
  have sq := isPullback_homMk B S hS X.2 hV Y.2 hP (IsPullback.of_hasPullback h f.hom).flip
  have := isFlat_isStableUnderBaseChange B S hS
  obtain ⟨U, a, b, hb, hU, _, _⟩ := exists_affine_flat_surjective B S hS hP
    (hqc (yoneda.obj V) hV (isQuasiCompactSpace_yoneda_of_isAffine B S hS V T.property) h)
    (pullback.fst h f.hom)
    (MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := fun ⦃F G : AlgebraicSpaces B S hS⦄ (k : F ⟶ G) ↦ IsFlat B S hS k.hom)
      sq hflat)
    (isSurjective_of_isPullback B S hS sq hsurj)
  let b' : (⟨U, hU⟩ : BigAffineFppf B S hS) ⟶ T := ObjectProperty.homMk b
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj U) := hU
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj V) := T.property
  refine ⟨PreZeroHypercover.singleton b', inferInstance, ?_, fun _ ↦
    ⟨Classical.arbitrary I, a ≫ pullback.snd h f.hom, ?_⟩⟩
  · rw [PreZeroHypercover.presieve₀_singleton, Presieve.map_singleton]
    exact Scheme.Hom.singleton_mem_fpqcPrecoverage ((BigFppfOver.toScheme B S hS).map b)
  · change (a ≫ pullback.snd h f.hom) ≫ f.hom = yoneda.map b ≫ h
    rw [hb, Category.assoc, Category.assoc, pullback.condition]

end AlgebraicGeometry.Space
