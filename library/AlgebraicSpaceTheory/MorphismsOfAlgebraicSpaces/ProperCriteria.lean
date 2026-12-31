/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/ProperCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, statements and docstrings
revised.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Groupoids.GroupActionRelation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.DimensionSemicontinuity
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyClosed
public import Preliminaries.Tags.StacksAttribute

/-!
# Local criteria for properness of a morphism of algebraic spaces

A morphism is proper if and only if its base changes along all morphisms from schemes, from affine
schemes, along one surjective étale chart, or over the members of a Zariski covering are proper.

## Main results

* `AlgebraicGeometry.Space.isProper_tfae`: the five equivalent conditions.
* `AlgebraicGeometry.Space.isProper_pullback_fst`: the base change of a proper morphism is proper.

## References

* [Stacks Project, Tag 083R](https://stacks.math.columbia.edu/tag/083R)
* [Stacks Project, Tag 04WP](https://stacks.math.columbia.edu/tag/04WP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### Exchanging the two projections of a fibre product -/

/-- The first projection of a fibre product is separated if the second projection of the symmetric
fibre product is. -/
theorem isSeparated_pullback_fst_of_snd (f : X ⟶ Y) (g : Z ⟶ Y)
    (h : IsSeparated B S hS (pullback.snd f g)) :
    IsSeparated B S hS (pullback.fst g f) := by
  have h' := isSeparated_comp B S hS (pullbackSymmetry g f).hom (pullback.snd f g)
    (isSeparated_of_isIso B S hS _) h
  rwa [pullbackSymmetry_hom_comp_snd] at h'

/-- The second projection of a fibre product is separated if the first projection of the symmetric
fibre product is. -/
theorem isSeparated_pullback_snd_of_fst (f : X ⟶ Y) (g : Z ⟶ Y)
    (h : IsSeparated B S hS (pullback.fst g f)) :
    IsSeparated B S hS (pullback.snd f g) := by
  have h' := isSeparated_comp B S hS (pullbackSymmetry f g).hom (pullback.fst g f)
    (isSeparated_of_isIso B S hS _) h
  rwa [pullbackSymmetry_hom_comp_fst] at h'

/-! ### The base change of a proper morphism -/

/-- The base change of a proper morphism is proper [Stacks Project, Tag 04WP]. -/
theorem isProper_pullback_fst (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hZ : IsAlgebraicSpace B S hS Z) (f : X ⟶ Y) (g : Z ⟶ Y) (hf : IsProper B S hS f) :
    IsProper B S hS (pullback.fst g f) :=
  (isProper_isStableUnderBaseChange B S hS).of_isPullback
    (AlgebraicSpaces.isPullback_fiberProduct B S hS
      (ObjectProperty.homMk g : (⟨Z, hZ⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩)
      (ObjectProperty.homMk f : (⟨X, hX⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩)).flip hf

/-! ### Quasi-compactness and finite type -/

/-- A quasi-compact base change along a morphism from an affine scheme has quasi-compact source. -/
private theorem isQuasiCompactSpace_pullback_of_isQuasiCompact (f : X ⟶ Y)
    (W : BigFppfOver B S hS) (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj W))
    (g : yoneda.obj W ⟶ Y) (h : IsQuasiCompact B S hS (pullback.fst g f)) :
    IsQuasiCompactSpace B S hS (pullback g f) := by
  have _ : IsAffine ((BigFppfOver.toScheme B S hS).obj W) := hW
  exact isQuasiCompactSpace_of_iso B S hS
    (asIso (pullback.snd (𝟙 (yoneda.obj W)) (pullback.fst g f)))
    (h (yoneda.obj W) (isAlgebraicSpace_yoneda B S hS W)
      ((isQuasiCompactSpace_iff_compactSpace_points B S hS _
        (isAlgebraicSpace_yoneda B S hS W)).mpr (compactSpace_points_yoneda B S hS W)) (𝟙 _))

/-- A morphism is locally of finite type if its base changes over the members of a Zariski covering
of the target are. -/
private theorem isLocallyOfFiniteType_of_isZariskiCover_target (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) {I : Type u} (U : I → Subfunctor Y)
    (hU : IsZariskiCover B S hS I U)
    (h : ∀ i, IsLocallyOfFiniteType B S hS (pullback.fst (U i).ι f)) :
    IsLocallyOfFiniteType B S hS f := by
  refine ((isLocallyOfFiniteType_tfae B S hS hX hY f).out 9 1).mp ?_
  refine ⟨I, U, hU, fun i ↦ ?_⟩
  have hsq := Subfunctor.isPullback_preimage f (U i)
  have hPB : IsAlgebraicSpace B S hS (pullback (U i).ι f) :=
    isAlgebraicSpace_pullback B S hS (U i).ι f (hU.1 i).1 hX hY
  have hP : IsAlgebraicSpace B S hS ((U i).preimage f).toFunctor :=
    hPB.of_iso hsq.isoPullback.symm
  have hfp : IsLocallyOfFiniteType B S hS ((U i).fromPreimage f) := by
    rw [← hsq.isoPullback_hom_fst]
    exact isLocallyOfFiniteType_comp B S hS hP hPB (hU.1 i).1 _ _
      (isLocallyOfFiniteType_of_isEtale B S hS hPB (isEtale_of_isIso B S hS _)) (h i)
  refine ⟨PUnit.{u + 1}, fun _ ↦ ⊤, isZariskiCover_top hP, fun _ ↦ ?_⟩
  exact isLocallyOfFiniteType_comp B S hS (isOpenSubspace_top hP).1 hP (hU.1 i).1 _ _
    (isLocallyOfFiniteType_of_isEtale B S hS hP (isEtale_of_isIso B S hS _)) hfp

/-! ### The criteria -/

/-- A morphism of algebraic spaces is proper if its base change along a surjective étale chart of
the target is. -/
private theorem isProper_of_etale_cover (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) {V : BigFppfOver B S hS} (g : yoneda.obj V ⟶ Y)
    (hgsurj : IsSurjective B S hS g) (hgetale : IsEtale B S hS g)
    (hp : IsProper B S hS (pullback.fst g f)) : IsProper B S hS f :=
  ⟨isSeparated_of_etaleChart B S hS hX
      ((presheafSurjective_iff_isSurjective_yoneda B S hS Y hY V g).mpr hgsurj)
      (presheaf_etale_of_isEtale B S hS hgetale)
      (isSeparated_pullback_snd_of_fst B S hS f g hp.1),
    ⟨((isLocallyOfFiniteType_tfae B S hS hX hY f).out 5 1).mp
        (by exact ⟨V, g, hgsurj, hgetale, hp.2.1.1⟩),
      ((isQuasiCompact_tfae B S hS hX hY f).out 4 1).mp
        (by exact ⟨V, g, hgsurj, hgetale, hp.2.1.2⟩)⟩,
    ((universallyClosed_tfae B S hS hX hY f).out 4 1).mp
      (by exact ⟨V, g, hgsurj, hgetale, hp.2.2⟩)⟩

/-- A morphism of algebraic spaces is proper if its base changes to the members of a Zariski cover
of the target are. -/
private theorem isProper_of_isZariskiCover (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) {I : Type u} (U : I → Subfunctor Y)
    (hU : IsZariskiCover B S hS I U) (hp : ∀ i, IsProper B S hS (pullback.fst (U i).ι f)) :
    IsProper B S hS f :=
  ⟨isSeparated_of_zariskiCover B S hS hX hU
      fun i ↦ isSeparated_pullback_snd_of_fst B S hS f (U i).ι (hp i).1,
    ⟨isLocallyOfFiniteType_of_isZariskiCover_target B S hS hX hY f U hU
        fun i ↦ (hp i).2.1.1,
      ((isQuasiCompact_tfae B S hS hX hY f).out 6 1).mp
        (by exact ⟨I, U, hU, fun i ↦ (hp i).2.1.2⟩)⟩,
    ((universallyClosed_tfae B S hS hX hY f).out 5 1).mp
      (by exact ⟨I, U, hU, fun i ↦ (hp i).2.2⟩)⟩

/-- For a morphism `f : X ⟶ Y` of algebraic spaces the following are equivalent: `f` is proper; its
base change along every morphism from a scheme is proper; the same for affine schemes; its base
change along one surjective étale morphism from a scheme is proper; its base change over each member
of some Zariski covering of `Y` is proper. -/
@[stacks 083R]
theorem isProper_tfae (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (f : X ⟶ Y) :
    List.TFAE
      [IsProper B S hS f,
        ∀ (W : BigFppfOver B S hS) (g : yoneda.obj W ⟶ Y),
          IsProper B S hS (pullback.fst g f),
        ∀ (W : BigFppfOver B S hS) (g : yoneda.obj W ⟶ Y),
          IsAffine ((BigFppfOver.toScheme B S hS).obj W) →
            IsProper B S hS (pullback.fst g f),
        ∃ (V : BigFppfOver B S hS) (g : yoneda.obj V ⟶ Y),
          IsSurjective B S hS g ∧ IsEtale B S hS g ∧
            IsProper B S hS (pullback.fst g f),
        ∃ (I : Type u) (U : I → Subfunctor Y) (_ : IsZariskiCover B S hS I U),
          ∀ i, IsProper B S hS (pullback.fst (U i).ι f)] := by
  tfae_have 1 → 2 := fun hf W g ↦
    isProper_pullback_fst B S hS hX hY (isAlgebraicSpace_yoneda B S hS W) f g hf
  tfae_have 2 → 3 := fun hf W g _ ↦ hf W g
  tfae_have 3 → 1 := fun hf ↦
    ⟨(isSeparated_iff_affine B S hS hX f).2 fun W hW g ↦
        isSeparated_pullback_snd_of_fst B S hS f g (hf W g hW).1,
      ⟨isLocallyOfFiniteType_of_pullback_fst_of_isAffine B S hS hX hY f
          fun W g hW ↦ (hf W g hW).2.1.1,
        isQuasiCompact_of_isQuasiCompactSpace_pullback_affine B S hS hX hY f
          fun W hW g ↦ isQuasiCompactSpace_pullback_of_isQuasiCompact B S hS f W hW g
            (hf W g hW).2.1.2⟩,
      ((universallyClosed_tfae B S hS hX hY f).out 3 1).mp fun W g hW ↦
        isClosed_of_universallyClosed B S hS (isAlgebraicSpace_yoneda B S hS W) _
          (hf W g hW).2.2⟩
  tfae_have 1 → 4 := fun hf ↦ by
    obtain ⟨V, g, hgsurj, hgetale⟩ := hY.exists_atlas
    exact ⟨V, g, (presheafSurjective_iff_isSurjective_yoneda B S hS Y hY V g).mp hgsurj,
      isEtale_of_presheaf_etale B S hS hgetale,
      isProper_pullback_fst B S hS hX hY (isAlgebraicSpace_yoneda B S hS V) f g hf⟩
  tfae_have 4 → 1 := fun ⟨_, _, hgsurj, hgetale, hp⟩ ↦
    isProper_of_etale_cover B S hS hX hY f _ hgsurj hgetale hp
  tfae_have 1 → 5 := fun hf ↦
    ⟨PUnit.{u + 1}, fun _ ↦ ⊤, isZariskiCover_top hY,
      fun _ ↦ isProper_pullback_fst B S hS hX hY (isOpenSubspace_top hY).1 f _ hf⟩
  tfae_have 5 → 1 := fun ⟨_, U, hU, hp⟩ ↦ isProper_of_isZariskiCover B S hS hX hY f U hU hp
  tfae_finish

end AlgebraicGeometry.Space

end
