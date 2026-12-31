/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/OpenImmersionCoverRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.ZariskiCoverSizeBound
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.CoproductSummands
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.PointSetCoverLocallySurjective

/-!
# Sheaves covered by representable open subfunctors

A sheaf for the fppf topology that has representable open immersions $W_i → G$ whose images cover
the points of $G$ is representable, when the index set and the schemes $W_i$ are small enough for
the site.

## Main results

* `AlgebraicGeometry.Space.isSurjective_of_isLocallySurjective`: a locally surjective morphism of
  presheaves is surjective on points.
* `AlgebraicGeometry.Space.range_eq_openSubspaceOfPoints_of_isOpenImmersion`: the image of an open
  immersion from a representable presheaf is the open subspace on its set of points.
* `AlgebraicGeometry.Space.isLocallySurjective_sigmaDesc_of_isOpenImmersion`: open immersions from
  representable presheaves whose images cover the points are jointly locally surjective.
* `AlgebraicGeometry.Space.isRepresentable_of_isOpenImmersion_cover`: a sheaf with such a covering
  is representable.

## References

* [Stacks Project, Tag 01JJ](https://stacks.math.columbia.edu/tag/01JJ)
* [Stacks Project, Tag 02YU](https://stacks.math.columbia.edu/tag/02YU)
* [Stacks Project, Tag 03BU](https://stacks.math.columbia.edu/tag/03BU)
* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
-/

@[expose] public section

open Cardinal CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A locally surjective morphism of presheaves on the big fppf site is surjective on points. -/
theorem isSurjective_of_isLocallySurjective {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G)
    (hf : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) f) :
    IsSurjective B S hS f := by
  intro y
  obtain ⟨q, rfl⟩ := Quot.exists_rep y
  have _ := hf
  have hne : Nonempty ((BigFppfOver.toScheme B S hS).obj
      (FieldValuedPoint.siteObject B S hS G q)) :=
    inferInstanceAs (Nonempty (Spec (CommRingCat.of q.carrier)))
  obtain ⟨c, g, ⟨t, ht⟩, z, -⟩ := BigFppfOver.exists_mem_arrows_mem_range B S hS
    (Presheaf.imageSieve_mem (BigFppfOver.topology B S hS) f
      (U := op (FieldValuedPoint.siteObject B S hS G q)) q.value) (Classical.arbitrary _)
  obtain ⟨Ω, instΩ, hΩ, ρ, -⟩ := exists_fieldSpec_at_point B c.left.2 z
  set W : BigFppfOver B S hS := Over.mk (⟨ρ ≫ c.hom.hom⟩ : B.obj hΩ ⟶ B.obj hS) with hW
  set σ : W ⟶ c := Over.homMk (⟨ρ⟩ : B.obj hΩ ⟶ c.left) (by ext; rfl) with hσ
  refine ⟨FieldValuedPoint.class B S hS F
      { carrier := Ω, contained := hΩ, toBase := ρ ≫ c.hom.hom, value := F.map σ.op t }, ?_⟩
  rw [pointsMap_class]
  refine FieldValuedPoint.class_eq_class_of_hasCommonExtension B S hS G
    ⟨_, FieldValuedPoint.dominates_refl B S hS G _, ⟨σ ≫ g, ?_⟩⟩
  change G.map (σ ≫ g).op q.value = f.app _ (F.map σ.op t)
  rw [NatTrans.naturality_apply f σ.op t, ht, op_comp, G.map_comp, types_comp_apply]

/-- The image of a morphism of presheaves lies in the open subspace on the image of its points. -/
theorem range_le_openSubspaceOfPoints_range {A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (k : A ⟶ G) :
    Subfunctor.range k ≤ openSubspaceOfPoints B S hS G (Set.range (pointsMap B S hS A k)) := by
  rintro T _ ⟨a, rfl⟩
  have he : yonedaEquiv.symm (k.app T a) = yonedaEquiv.symm a ≫ k :=
    (yonedaEquiv_symm_naturality_right _ _ _).symm
  rw [mem_openSubspaceOfPoints_iff, he, pointsMap_comp]
  exact Set.range_comp_subset_range _ _

/-- The image of an open immersion from a representable presheaf is the open subspace on the set of
its points. -/
theorem range_eq_openSubspaceOfPoints_of_isOpenImmersion {W : BigFppfOver B S hS}
    (k : yoneda.obj W ⟶ G) (hk : IsOpenImmersion B S hS k) :
    Subfunctor.range k =
      openSubspaceOfPoints B S hS G (Set.range (pointsMap B S hS (yoneda.obj W) k)) := by
  have _ : Mono k := mono_of_presheaf_isOpenImmersion hk
  set e := asIso (Subfunctor.toRange k) with he
  have hιfac : e.inv ≫ k = (Subfunctor.range k).ι :=
    (Iso.inv_comp_eq e).2 (Subfunctor.toRange_ι k).symm
  have hι : IsOpenImmersion B S hS (Subfunctor.range k).ι := by
    rw [← hιfac]
    exact MorphismProperty.RespectsIso.precomp _ e.inv k hk
  have hspace : IsAlgebraicSpace B S hS (Subfunctor.range k).toFunctor :=
    (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS W).of_iso e
  refine le_antisymm (range_le_openSubspaceOfPoints_range B S hS k) ?_
  refine le_of_range_pointsMap_ι_subset B S hS ⟨hspace, hι⟩ ?_
  rw [range_pointsMap_ι_openSubspaceOfPoints, range_pointsMap_ι_range]

/-- Open immersions $W_i → G$ from representable presheaves whose images cover the points of $G$
give a locally surjective morphism $∐ W_i → G$. -/
theorem isLocallySurjective_sigmaDesc_of_isOpenImmersion {ι : Type u}
    {W : ι → BigFppfOver B S hS} (k : ∀ i, yoneda.obj (W i) ⟶ G)
    (hk : ∀ i, IsOpenImmersion B S hS (k i))
    (hcov : ⋃ i, Set.range (pointsMap B S hS (yoneda.obj (W i)) (k i)) = Set.univ) :
    Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Sigma.desc k) :=
  isLocallySurjective_sigmaDesc_of_range_eq_openSubspaceOfPoints B S hS _
    (fun i ↦ isOpen_range_pointsMap_of_isOpenImmersion B S hS (k i) (hk i)) hcov k
    (fun i ↦ range_eq_openSubspaceOfPoints_of_isOpenImmersion B S hS (k i) (hk i))

/-- Let $G$ be a sheaf for the fppf topology with open immersions $W_i → G$ from representable
presheaves whose images cover the points of $G$. If the index set and the sizes of the $W_i$ are
bounded below the cutoff of the site, then $G$ is representable. -/
theorem isRepresentable_of_isOpenImmersion_cover
    (hG : Presheaf.IsSheaf (BigFppfOver.topology B S hS) G)
    {ι : Type u} (hι : #ι < B.cutoff) {μ : Cardinal.{u}} (hμ : μ < B.cutoff)
    {W : ι → BigFppfOver B S hS}
    (hW : ∀ i, ((BigFppfOver.toScheme B S hS).obj (W i)).size ≤ μ)
    (k : ∀ i, yoneda.obj (W i) ⟶ G) (hk : ∀ i, IsOpenImmersion B S hS (k i))
    (hcov : ⋃ i, Set.range (pointsMap B S hS (yoneda.obj (W i)) (k i)) = Set.univ) :
    G.IsRepresentable :=
  isRepresentable_of_zariskiCover_of_size_le B S hS hG hι hμ W hW k hk
    (isLocallySurjective_sigmaDesc_of_isOpenImmersion B S hS k hk hcov)

/-- The statement of `AlgebraicGeometry.Space.isRepresentable_of_isOpenImmersion_cover`, with the
condition that the images of the $W_i$ contain the image of a locally surjective morphism $F → G$ on
points. -/
theorem isRepresentable_of_isOpenImmersion_cover_of_chart
    (hG : Presheaf.IsSheaf (BigFppfOver.topology B S hS) G)
    {ι : Type u} (hι : #ι < B.cutoff) {μ : Cardinal.{u}} (hμ : μ < B.cutoff)
    {W : ι → BigFppfOver B S hS}
    (hW : ∀ i, ((BigFppfOver.toScheme B S hS).obj (W i)).size ≤ μ)
    (k : ∀ i, yoneda.obj (W i) ⟶ G) (hk : ∀ i, IsOpenImmersion B S hS (k i))
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (chart : F ⟶ G)
    (hchart : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) chart)
    (hsub : Set.range (pointsMap B S hS F chart) ⊆
      ⋃ i, Set.range (pointsMap B S hS (yoneda.obj (W i)) (k i))) :
    G.IsRepresentable :=
  isRepresentable_of_isOpenImmersion_cover B S hS hG hι hμ hW k hk
    (Set.eq_univ_of_univ_subset
      (le_trans (le_of_eq (isSurjective_of_isLocallySurjective B S hS chart hchart).range_eq.symm)
        hsub))

end AlgebraicGeometry.Space

end

end
