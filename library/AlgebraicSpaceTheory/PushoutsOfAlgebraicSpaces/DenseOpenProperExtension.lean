/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NagataCompactification/DenseOpenProperExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Basic
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowupStrictTransformSeparation
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupCompositeCentre
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformEtaleChartSubspace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RangeOfMonomorphism
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ClosedSubspaceExtension
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.OpenImmersionAfterBlowup
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AlternatingCech.DiagonalComplementQuasiSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothFlat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsOpenEmbedding
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StrictTransformIsoNearClosure
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.OffDiagonalBlowup
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.OffDiagonalBoundary
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.OffDiagonalClosure

/-!
# Separated extensions of dense open immersions

## Main results

* `AlgebraicGeometry.Space.preimage_range_subset_range_of_denseRange`,
  `AlgebraicGeometry.Space.preimage_range_comp_subset_range_of_denseRange`: let `ψ : V ⟶ U` be
  separated and `U₂ ⟶ V` a morphism with dense image over an open subspace `U₂ ⊆ U`; then every
  point of `V` over `U₂` lies in the image of `U₂`

## References

* [Stacks Project, Tag 04NX](https://stacks.math.columbia.edu/tag/04NX)
* [Stacks Project, Tag 0F4B](https://stacks.math.columbia.edu/tag/0F4B)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Topology

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance] pointTopology

/-- Let `P ⊆ V` be an open subspace and `j : U ⟶ P` a morphism with closed image such that `U ⟶ V`
has dense image.  Then `j` is surjective on points. -/
private theorem range_pointsMap_eq_univ_of_denseRange_comp_ι {U V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {P : Subfunctor V} (hP : IsOpenSubspace B S hS P) {j : U ⟶ P.toFunctor}
    (hj : IsClosed (Set.range (pointsMap B S hS U j)))
    (hd : DenseRange (pointsMap B S hS U (j ≫ P.ι))) :
    Set.range (pointsMap B S hS U j) = Set.univ := by
  rw [← hj.closure_eq,
    (isOpenEmbedding_pointsMap B S hS P.ι hP.2).isInducing.closure_eq_preimage_closure_image,
    ← Set.range_comp, ← pointsMap_comp, hd.closure_range, Set.preimage_univ]

/-- Let `ψ : V ⟶ X` be separated, `ι : W ⟶ X` an open immersion and `j : U₂ ⟶ V` a morphism with
dense image such that `j ≫ ψ = a ≫ ι` for a proper `a : U₂ ⟶ W`.  Then every point of `V` over the
image of `ι` lies in the image of `j`. -/
theorem preimage_range_subset_range_of_denseRange {X V W U₂ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hV : IsAlgebraicSpace B S hS V)
    (hW : IsAlgebraicSpace B S hS W) (hU₂ : IsAlgebraicSpace B S hS U₂) {ψ : V ⟶ X}
    (hψ : IsSeparated B S hS ψ) {ι : W ⟶ X} (hι : IsOpenImmersion B S hS ι) {j : U₂ ⟶ V}
    {a : U₂ ⟶ W} (ha : IsProper B S hS a) (h : j ≫ ψ = a ≫ ι)
    (hd : DenseRange (pointsMap B S hS U₂ j)) :
    pointsMap B S hS V ψ ⁻¹' Set.range (pointsMap B S hS W ι) ⊆
      Set.range (pointsMap B S hS U₂ j) := by
  have : Mono ι := mono_of_presheaf_isOpenImmersion hι
  set Ui := Subfunctor.range ι with hUi
  have hUio : IsOpenSubspace B S hS Ui := isOpenSubspace_subfunctorRange B S hS hW hι
  set P := Ui.preimage ψ with hP
  have hPo : IsOpenSubspace B S hS P := isOpenSubspace_preimage B S hS ψ Ui hX hV hUio
  have hle : Subfunctor.range j ≤ P := by
    rw [hP, ← Subfunctor.image_le_iff, ← Subfunctor.range_comp, h]
    exact Subfunctor.range_comp_le a ι
  let j' : U₂ ⟶ P.toFunctor := Subfunctor.lift j hle
  have hj' : j' ≫ P.ι = j := Subfunctor.lift_ι _ _
  have hj'ψ : j' ≫ Ui.fromPreimage ψ = a ≫ Subfunctor.toRange ι := by
    refine (cancel_mono Ui.ι).1 ?_
    rw [Category.assoc, Subfunctor.fromPreimage_ι, reassoc_of% hj', Category.assoc,
      Subfunctor.toRange_ι, h]
  have hsep : IsSeparated B S hS (Ui.fromPreimage ψ) := by
    refine isSeparated_of_comp_mono _ Ui.ι inferInstance ?_
    rw [Subfunctor.fromPreimage_ι]
    exact isSeparated_comp B S hS _ _
      (isSeparated_of_mono (B := B) (S := S) (hS := hS) _ inferInstance) hψ
  have hprop : IsProper B S hS j' := by
    refine isProper_of_comp_of_isSeparated B S hS hU₂ hPo.1 hUio.1 j' _ ?_ hsep
    rw [hj'ψ]
    exact isProper_comp B S hS hU₂ hW hUio.1 _ _ ha (isProper_of_isIso B S hS _)
  have huniv := range_pointsMap_eq_univ_of_denseRange_comp_ι hPo
    (isClosed_range_pointsMap_of_isProper B S hS hPo.1 hprop) (by rwa [hj'])
  intro v hv
  obtain ⟨p, rfl⟩ : v ∈ subspacePointSet B S hS V P := by
    rwa [hP, subspacePointSet_preimage, hUi, subspacePointSet_range]
  obtain ⟨u, hu⟩ : p ∈ Set.range (pointsMap B S hS U₂ j') := huniv ▸ Set.mem_univ p
  exact ⟨u, by rw [← hj', pointsMap_comp_apply, hu]⟩

/-- Let `ψ : V ⟶ U` be separated and `j : U₂ ⟶ V` a morphism with dense image such that `j ≫ ψ` is
an open immersion.  Then every point of `V` over the image of `U₂` lies in the image of `j`. -/
theorem preimage_range_comp_subset_range_of_denseRange {U V U₂ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hU : IsAlgebraicSpace B S hS U) (hV : IsAlgebraicSpace B S hS V)
    (hU₂ : IsAlgebraicSpace B S hS U₂) {ψ : V ⟶ U} (hψ : IsSeparated B S hS ψ) {j : U₂ ⟶ V}
    (hi : IsOpenImmersion B S hS (j ≫ ψ)) (hd : DenseRange (pointsMap B S hS U₂ j)) :
    pointsMap B S hS V ψ ⁻¹' Set.range (pointsMap B S hS U₂ (j ≫ ψ)) ⊆
      Set.range (pointsMap B S hS U₂ j) :=
  preimage_range_subset_range_of_denseRange hU hV hU₂ hU₂ hψ hi (isProper_of_isIso B S hS (𝟙 U₂))
    (Category.id_comp _).symm hd

end AlgebraicGeometry.Space
