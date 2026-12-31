/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatteningBlowupComposite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FlatteningBlowupEtaleBase
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformFlatCompositionUnassumed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.ModulePullbackAlongIso

/-!
# A flat strict transform stays flat after a further blowup

Let `c : W₁ ⟶ W` be the blowup of `W` in `Z` such that the strict transform of a module `G` is of
finite presentation and flat over `W₁`.  The same holds after the blowup of `W₁` in the inverse
image of a further closed subspace `Z'` of `W`; the composite is the blowup of `W` in `Z + Z'`.
This is a step of the proof of Stacks 087C.

## Main results

* `AlgebraicGeometry.Space.isFinitePresentationOnSite_isFlatOver_strictTransformSheaf`: the strict
  transform of a flat module of finite presentation.
* `AlgebraicGeometry.Space.exists_isBlowupAlong_sum_isFinitePresentation_isFlatOver`: the further
  blowup.

## References

* [Stacks Project, Tag 087C](https://stacks.math.columbia.edu/tag/087C)
* [Stacks Project, Tag 085Y](https://stacks.math.columbia.edu/tag/085Y)
* [Stacks Project, Tag 0865](https://stacks.math.columbia.edu/tag/0865)
* [Stacks Project, Tag 0868](https://stacks.math.columbia.edu/tag/0868)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A blowup is surjective on the points outside its centre (Stacks 085T, part (1)). -/
theorem compl_subspacePointSet_subset_range_of_isBlowupAlong {W W₁ : AlgebraicSpaces B S hS}
    {Z : ClosedSubspaces B S hS W.1} {c : W₁ ⟶ W} (hc : IsBlowupAlong B S hS Z c) :
    (subspacePointSet B S hS W.1 Z.1)ᶜ ⊆ Set.range (pointsMap B S hS W₁.1 c.hom) := by
  intro p hp
  set O := openComplementOfClosedSubspace B S hS W Z
  rw [← subspacePointSet_openComplement B S hS W Z] at hp
  obtain ⟨q, rfl⟩ := hp
  have := isIso_fromPreimage_openComplement hc
  obtain ⟨r, hr⟩ := isSurjective_of_isIso B S hS (O.1.fromPreimage c.hom) q
  refine ⟨pointsMap B S hS _ (O.1.preimage c.hom).ι r, ?_⟩
  rw [← pointsMap_comp_apply, ← (Subfunctor.isPullback_preimage c.hom O.1).w,
    pointsMap_comp_apply, hr]

/-- Let `c : W₁ ⟶ W` be the blowup of `W` in `Z`, and `Z'` a closed subspace of `W`.  Then
`|Z + Z'| = |Z| ∪ |c|(|c⁻¹(Z')|)`. -/
theorem isCompositeCentre_sumClosedSubspaces {W W₁ : AlgebraicSpaces B S hS}
    {Z : ClosedSubspaces B S hS W.1} {c : W₁ ⟶ W} (hc : IsBlowupAlong B S hS Z c)
    (Z' : ClosedSubspaces B S hS W.1) :
    IsCompositeCentre B S hS c Z (preimageClosedSubspace c Z')
      (sumClosedSubspaces B S hS W Z Z') := by
  change subspacePointSet B S hS W.1 (sumClosedSubspaces B S hS W Z Z').1 =
    subspacePointSet B S hS W.1 Z.1 ∪
      pointsMap B S hS W₁.1 c.hom '' Set.range (pointsMap B S hS _ (Z'.1.preimage c.hom).ι)
  rw [subspacePointSet_sumClosedSubspaces, range_pointsMap_preimage_ι,
    Set.image_preimage_eq_inter_range]
  apply le_antisymm
  · rintro p (hp | hp)
    · exact Or.inl hp
    · by_cases hpZ : p ∈ subspacePointSet B S hS W.1 Z.1
      · exact Or.inl hpZ
      · exact Or.inr ⟨hp, compl_subspacePointSet_subset_range_of_isBlowupAlong hc hpZ⟩
  · exact Set.union_subset_union_right _ Set.inter_subset_left

/-- Let `c : W₁ ⟶ W` be the blowup of `W` in `Z`, and `G` a module of finite presentation on `T`,
flat over `W`.  Then the strict transform of `G` is of finite presentation and flat over `W₁`. -/
theorem isFinitePresentationOnSite_isFlatOver_strictTransformSheaf
    {W T W₁ : AlgebraicSpaces B S hS} (g : T ⟶ W) (G : Modules.{u, u} B S hS T.1 T.2)
    (hfp : G.IsFinitePresentationOnSite) (hflat : IsFlatOver B S hS T.2 g.hom G)
    {Z : ClosedSubspaces B S hS W.1} {c : W₁ ⟶ W} (hc : IsBlowupAlong B S hS Z c) :
    (strictTransformSheaf B S hS g c (Z.1.preimage c.hom) G).IsFinitePresentationOnSite ∧
      IsFlatOver B S hS (strictTransformPullback B S hS g c).2
        (strictTransformPullbackToBlowUp B S hS g c).hom
        (strictTransformSheaf B S hS g c (Z.1.preimage c.hom) G) := by
  have hqc : G.IsQuasicoherentOnSite := inferInstance
  have := isIso_strictTransformSheafQuotient_of_isFlatOverAtGeometricPoint B S hS g c Z G hqc hc
    fun xbar _ ↦ (isFlatOver_iff_forall_isFlatOverAtGeometricPoint B S hS _ G).1 hflat xbar
  have eQ := (asIso (strictTransformSheafQuotient B S hS g c (Z.1.preimage c.hom) G)).symm
  have hQfp := isFinitePresentationOnSite_modulePullback B S hS
    (strictTransformPullbackToSource B S hS g c) _ hfp
  have hQqc := (inferInstance : ((modulePullback B S hS
    (strictTransformPullbackToSource B S hS g c)).obj G).IsQuasicoherentOnSite)
  exact ⟨SheafOfModules.IsFinitePresentationOnSite.of_iso eQ.symm hQfp,
    (isFlatOver_iff_of_iso B S hS _ _ eQ).2 (isFlatOver_modulePullback B S hS
      (AlgebraicSpaces.isPullback_fiberProduct B S hS g c) G hflat)⟩

/-- Let `c : W₁ ⟶ W` be the blowup of `W` in `Z`, and `G` a module on `T` whose strict transform
along `c` is of finite presentation and flat over `W₁`.  Then, for each closed subspace `Z'` of `W`,
there is a morphism `c₂ : W₂ ⟶ W₁` such that `c₂ ≫ c` is the blowup of `W` in `Z + Z'` and the
strict transform of `G` along `c₂ ≫ c` is of finite presentation and flat over `W₂`. -/
theorem exists_isBlowupAlong_sum_isFinitePresentation_isFlatOver
    {W T W₁ : AlgebraicSpaces B S hS} (g : T ⟶ W) (G : Modules.{u, u} B S hS T.1 T.2)
    {Z : ClosedSubspaces B S hS W.1} (Z' : ClosedSubspaces B S hS W.1)
    {c : W₁ ⟶ W} (hc : IsBlowupAlong B S hS Z c)
    (hfp : (strictTransformSheaf B S hS g c (Z.1.preimage c.hom) G).IsFinitePresentationOnSite)
    (hflat : IsFlatOver B S hS (strictTransformPullback B S hS g c).2
      (strictTransformPullbackToBlowUp B S hS g c).hom
      (strictTransformSheaf B S hS g c (Z.1.preimage c.hom) G)) :
    ∃ (W₂ : AlgebraicSpaces B S hS) (c₂ : W₂ ⟶ W₁),
      IsBlowupAlong B S hS (sumClosedSubspaces B S hS W Z Z') (c₂ ≫ c) ∧
      (strictTransformSheaf B S hS g (c₂ ≫ c)
        ((sumClosedSubspaces B S hS W Z Z').1.preimage (c₂ ≫ c).hom) G).IsFinitePresentationOnSite ∧
      IsFlatOver B S hS (strictTransformPullback B S hS g (c₂ ≫ c)).2
        (strictTransformPullbackToBlowUp B S hS g (c₂ ≫ c)).hom
        (strictTransformSheaf B S hS g (c₂ ≫ c)
          ((sumClosedSubspaces B S hS W Z Z').1.preimage (c₂ ≫ c).hom) G) := by
  obtain ⟨W₂, c₂, hc₂⟩ := exists_isBlowupAlong (preimageClosedSubspace c Z')
  have hY := hc.comp_sumClosedSubspaces hc₂
  obtain ⟨e, -, hblow, cmp, -⟩ := exists_strictTransformSheaf_comp_iso B S hS g c c₂
    Z (preimageClosedSubspace c Z') (sumClosedSubspaces B S hS W Z Z') G hc hc₂
    (isCompositeCentre_sumClosedSubspaces hc Z') hY
  obtain ⟨hQfp, hQflat⟩ :=
    isFinitePresentationOnSite_isFlatOver_strictTransformSheaf _ _ hfp hflat hc₂
  have hNfp := (isFinitePresentationOnSite_modulePullback_iso_iff e _).1
    (SheafOfModules.IsFinitePresentationOnSite.of_iso cmp.symm hQfp)
  refine ⟨W₂, c₂, hY, hNfp, ?_⟩
  refine (isFlatOver_modulePullback_iso_iff e _ _ inferInstance).1 ?_
  rw [hblow]
  exact (isFlatOver_iff_of_iso B S hS _ _ cmp).2 hQflat

end AlgebraicGeometry.Space

end
