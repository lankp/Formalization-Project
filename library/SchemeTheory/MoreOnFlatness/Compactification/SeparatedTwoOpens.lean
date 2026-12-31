/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Compactification/SeparatedTwoOpens.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Separatedness on a covering by two opens

## Main results

* `AlgebraicGeometry.isSeparated_of_sup_eq_top_of_isClosedImmersion_mapDesc`: let `X` be the union
  of two opens separated over `S`. If their intersection is closed in their fibre product over `S`,
  then `X` is separated over `S`.

## References

* [Stacks Project, Tag 0F3U](https://stacks.math.columbia.edu/tag/0F3U)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- An open separated over `S` is closed in its fibre square over `S`. -/
private theorem isClosedImmersion_mapDesc_self {X S : Scheme.{u}} (f : X ⟶ S) (U : X.Opens)
    [IsSeparated (U.ι ≫ f)] : IsClosedImmersion (pullback.mapDesc U.ι U.ι f) := by
  have h : pullback.mapDesc U.ι U.ι f = pullback.fst U.ι U.ι ≫ pullback.diagonal (U.ι ≫ f) := by
    apply pullback.hom_ext
    · simp [pullback.mapDesc, pullback.map]
    · simp [pullback.mapDesc, pullback.map, fst_eq_snd_of_mono_eq U.ι]
  rw [h]
  infer_instance

/-- The condition that `U ∩ V` be closed in `U ×_S V` is symmetric in `U` and `V`. -/
private theorem isClosedImmersion_mapDesc_symm {X S : Scheme.{u}} (f : X ⟶ S) (U V : X.Opens)
    (h : IsClosedImmersion (pullback.mapDesc U.ι V.ι f)) :
    IsClosedImmersion (pullback.mapDesc V.ι U.ι f) := by
  refine (MorphismProperty.arrow_mk_iso_iff (P := @IsClosedImmersion) (Arrow.isoMk
    (pullbackSymmetry V.ι U.ι) (pullbackSymmetry (V.ι ≫ f) (U.ι ≫ f)) ?_)).mpr h
  change (pullbackSymmetry V.ι U.ι).hom ≫ pullback.mapDesc U.ι V.ι f =
    pullback.mapDesc V.ι U.ι f ≫ (pullbackSymmetry (V.ι ≫ f) (U.ι ≫ f)).hom
  apply pullback.hom_ext <;>
    simp [pullback.mapDesc, pullback.map,
      pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd]

/-- Let `X` be the union of the opens `U` and `V`, both separated over `S`.  If the morphism
`U ∩ V ⟶ U ×_S V` is a closed immersion, then `X` is separated over `S`. -/
@[stacks 0F3U]
theorem isSeparated_of_sup_eq_top_of_isClosedImmersion_mapDesc
    {X S : Scheme.{u}} (f : X ⟶ S) (U V : X.Opens)
    (hcover : U ⊔ V = ⊤)
    [IsSeparated (U.ι ≫ f)] [IsSeparated (V.ι ≫ f)]
    (hUV : IsClosedImmersion (pullback.mapDesc U.ι V.ι f)) :
    IsSeparated f := by
  let W (b : Bool) : X.Opens := bif b then U else V
  let 𝒰 := Scheme.openCoverOfIsOpenCover X W (.mk (by simpa [W, iSup_bool_eq] using hcover))
  refine ⟨IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion)
    (Scheme.Pullback.openCoverOfLeftRight 𝒰 𝒰 f f) fun ⟨i, j⟩ ↦ ?_⟩
  have h : IsClosedImmersion (pullback.mapDesc (𝒰.f i) (𝒰.f j) f) := by
    cases i <;> cases j
    exacts [isClosedImmersion_mapDesc_self f V, isClosedImmersion_mapDesc_symm f U V hUV, hUV,
      isClosedImmersion_mapDesc_self f U]
  have hp : IsPullback (pullback.fst _ _ ≫ 𝒰.f i) (pullback.mapDesc (𝒰.f i) (𝒰.f j) f)
      (pullback.diagonal f)
      (pullback.map _ _ _ _ (𝒰.f i) (𝒰.f j) (𝟙 S) (by simp) (by simp)) :=
    pullback_map_diagonal_isPullback (𝒰.f i) (𝒰.f j) f
  have hs : IsClosedImmersion (pullback.snd (pullback.diagonal f)
      (pullback.map (𝒰.f i ≫ f) (𝒰.f j ≫ f) f f (𝒰.f i) (𝒰.f j) (𝟙 S) (by simp) (by simp))) := by
    rwa [← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
      hp.isoPullback.hom, IsPullback.isoPullback_hom_snd]
  exact hs

end AlgebraicGeometry
