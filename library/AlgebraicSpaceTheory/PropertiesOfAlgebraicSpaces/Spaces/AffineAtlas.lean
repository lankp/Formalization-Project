/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineAtlas.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# Affine atlases of algebraic spaces

Each algebraic space over `S` has a surjective étale atlas that is a disjoint union of affine
schemes, each over an affine open of `S`.

## Main results

* `AlgebraicGeometry.IsAlgebraicSpace.exists_affine_coproduct_atlas`: the atlas, with its summands
  as objects of the big fppf site.
* `AlgebraicGeometry.IsAlgebraicSpace.exists_etale_surjective_coproduct_affine_cover`: the atlas,
  with its summands as schemes.

## References

* [Stacks Project, Tag 03FX](https://stacks.math.columbia.edu/tag/03FX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-! ### Affine opens over affine opens -/

/-- Let `q : X ⟶ Y` be a morphism of schemes. Each point of `X` has an affine open neighbourhood
contained in the preimage of an affine open of `Y`. -/
theorem Scheme.exists_affineOpen_le_preimage_affineOpen {X Y : Scheme.{u}} (q : X ⟶ Y)
    (x : X) : ∃ (A : X.affineOpens) (W : Y.affineOpens), x ∈ A.1 ∧ A.1 ≤ q ⁻¹ᵁ W.1 := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (a := q x) (Set.mem_univ _) isOpen_univ
  obtain ⟨_, ⟨A, hA, rfl⟩, hxA, hAW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (a := x) hxW (q ⁻¹ᵁ W : X.Opens).2
  exact ⟨⟨A, hA⟩, ⟨W, hW⟩, hxA, hAW⟩

/-- Let `q : X ⟶ Y` be a morphism of schemes. The affine opens of `X` contained in the preimage of
an affine open of `Y` cover `X`. -/
theorem Scheme.iSup_affineOpens_le_preimage_affineOpens {X Y : Scheme.{u}} (q : X ⟶ Y) :
    (⨆ A : {A : X.affineOpens // ∃ W : Y.affineOpens, A.1 ≤ q ⁻¹ᵁ W.1},
      (A.1.1 : X.Opens)) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨A, W, hxA, hAW⟩ := Scheme.exists_affineOpen_le_preimage_affineOpen q x
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨A, W, hAW⟩, hxA⟩

/-! ### Relative properties of morphisms of schemes -/

/-- A morphism from a coproduct of schemes is étale if it is étale on each summand. -/
theorem Etale.sigmaDesc {I : Type u} {Y : I → Scheme.{u}} {X : Scheme.{u}}
    (f : ∀ i, Y i ⟶ X) [∀ i, Etale (f i)] : Etale (Sigma.desc f) := by
  have : IsZariskiLocalAtSource (@Etale.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale) (Q := RingHom.Etale)
  exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun _ ↦ inferInstance

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism over `S` between the schemes of two objects of the big fppf site over `S` is the
image of a morphism of the site. -/
theorem BigFppfOver.exists_hom_of_comp_eq {X Y : BigFppfOver B S hS}
    (φ : (BigFppfOver.toScheme B S hS).obj X ⟶ (BigFppfOver.toScheme B S hS).obj Y)
    (hφ : φ ≫ B.inclusion.map Y.hom = B.inclusion.map X.hom) :
    ∃ ψ : X ⟶ Y, (BigFppfOver.toScheme B S hS).map ψ = φ :=
  ⟨Over.homMk (B.inclusion.preimage φ) (B.inclusion.map_injective
    (by rw [Functor.map_comp, B.inclusion.map_preimage]; exact hφ)),
    B.inclusion.map_preimage φ⟩

/-! ### Affine atlases -/

/-- A morphism of schemes `h : T ⟶ V` with `T` in the site makes `T` an object of the big fppf site
over `S`. -/
private noncomputable def BigFppfOver.ofHom {V : BigFppfOver B S hS} {T : Scheme.{u}}
    (hT : B.Contains T) (h : T ⟶ (BigFppfOver.toScheme B S hS).obj V) : BigFppfOver B S hS :=
  Over.mk (B.inclusion.preimage (X := B.obj hT) (Y := V.left) h ≫ V.hom)

/-- The structure morphism of `BigFppfOver.ofHom` is that of `V` after `h`. -/
private theorem BigFppfOver.inclusion_map_ofHom_hom {V : BigFppfOver B S hS} {T : Scheme.{u}}
    (hT : B.Contains T) (h : T ⟶ (BigFppfOver.toScheme B S hS).obj V) :
    B.inclusion.map (BigFppfOver.ofHom B S hS hT h).hom = h ≫ B.inclusion.map V.hom :=
  (B.inclusion.map_comp _ _).trans (congrArg (· ≫ B.inclusion.map V.hom)
    (B.inclusion.map_preimage (X := B.obj hT) (Y := V.left) h))

/-- The affine open subschemes of `X` over affine opens of `S` cover `X`. -/
private theorem surjective_sigmaDesc_affineOpens_over {X S : Scheme.{u}} (q : X ⟶ S) :
    Surjective (Sigma.desc fun i : {A : X.affineOpens // ∃ W : S.affineOpens, A.1 ≤ q ⁻¹ᵁ W.1} ↦
      (i.1.1 : X.Opens).ι) := by
  refine Surjective.sigmaDesc_of_union_range_eq_univ (Set.eq_univ_iff_forall.mpr fun x ↦ ?_)
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((Scheme.iSup_affineOpens_le_preimage_affineOpens q).ge (show x ∈ (⊤ : X.Opens) from trivial))
  exact Set.mem_iUnion.mpr ⟨i, ⟨x, hi⟩, rfl⟩

/-- An object `V` of the big fppf site over `S` has a surjective étale morphism from a disjoint
union `U` of affine open subschemes `W i`, each over an affine open of `S`. -/
private theorem BigFppfOver.exists_affine_coproduct_cover (V : BigFppfOver B S hS) :
    ∃ (U : BigFppfOver B S hS) (g : U ⟶ V)
      (I : Type u) (W : I → BigFppfOver B S hS) (j : ∀ i, W i ⟶ U)
      (e : (∐ fun i ↦ (BigFppfOver.toScheme B S hS).obj (W i)) ≅
        (BigFppfOver.toScheme B S hS).obj U),
      Surjective ((BigFppfOver.toScheme B S hS).map g) ∧
      Etale ((BigFppfOver.toScheme B S hS).map g) ∧
      (∀ i, IsAffine ((BigFppfOver.toScheme B S hS).obj (W i))) ∧
      (∀ i, Sigma.ι (fun i ↦ (BigFppfOver.toScheme B S hS).obj (W i)) i ≫ e.hom =
        (BigFppfOver.toScheme B S hS).map (j i)) ∧
      (∀ i, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (j i))) ∧
      (∀ i, ∃ (O : S.Opens), IsAffineOpen O ∧
        ∀ y : (BigFppfOver.toScheme B S hS).obj (W i),
          ((BigFppfOver.toScheme B S hS).map (j i) ≫ B.inclusion.map U.hom) y ∈ O) := by
  let X : Scheme.{u} := (BigFppfOver.toScheme B S hS).obj V
  let q : X ⟶ S := B.inclusion.map V.hom
  let I : Type u := {A : X.affineOpens // ∃ W : S.affineOpens, A.1 ≤ q ⁻¹ᵁ W.1}
  let Y : I → Scheme.{u} := fun i ↦ (i.1.1 : X.Opens)
  let a : (∐ Y) ⟶ X := Sigma.desc fun i ↦ (i.1.1 : X.Opens).ι
  have hY (i : I) : B.Contains (Y i) := (Scheme.size_coe_opens_le X i.1.1).trans_lt V.left.2
  have hZ : B.Contains (∐ Y) :=
    (schemeSize_coproduct_le Y X.size (Scheme.aleph0_le_size X)
      ((Cardinal.mk_le_of_injective Subtype.val_injective).trans (Scheme.mk_affineOpens_le_size X))
      fun i ↦ Scheme.size_coe_opens_le X i.1.1).trans_lt V.left.2
  let a' : B.obj hZ ⟶ V.left := B.inclusion.preimage a
  have ha : B.inclusion.map a' = a := B.inclusion.map_preimage (X := B.obj hZ) (Y := V.left) a
  choose j hj using fun i : I ↦ BigFppfOver.exists_hom_of_comp_eq B S hS
    (X := BigFppfOver.ofHom B S hS (V := V) (hY i) (i.1.1 : X.Opens).ι)
    (Y := BigFppfOver.ofHom B S hS (V := V) hZ a) (Sigma.ι Y i) (by
      rw [BigFppfOver.inclusion_map_ofHom_hom, BigFppfOver.inclusion_map_ofHom_hom]
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ B.inclusion.map V.hom) (Sigma.ι_comp_desc _ _)))
  refine ⟨_, Over.homMk a', I, _, j, Iso.refl _, ?_, ?_, fun i ↦ i.1.2,
    fun i ↦ (Category.comp_id _).trans (hj i).symm,
    fun i ↦ (hj i).symm ▸ (inferInstance : IsOpenImmersion (Sigma.ι Y i)), fun i ↦ ?_⟩
  · exact (ha ▸ surjective_sigmaDesc_affineOpens_over q : Surjective (B.inclusion.map a'))
  · exact (ha ▸ Etale.sigmaDesc _ : Etale (B.inclusion.map a'))
  · obtain ⟨A, hAW⟩ := i.2
    refine ⟨A.1, A.2, fun y ↦ ?_⟩
    rw [hj, BigFppfOver.inclusion_map_ofHom_hom]
    refine Set.mem_of_eq_of_mem (s := (A.1 : Set S)) (congrArg (fun k : Y i ⟶ S ↦ k y)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) (Sigma.ι_comp_desc _ _)))) ?_
    exact hAW y.property

/-- An algebraic space over `S` has a surjective étale atlas `f : yoneda.obj U ⟶ F` where `U` is the
disjoint union of affine schemes `W i` in the site, each over an affine open of `S`. The inclusions
`j i : W i ⟶ U` are open immersions, and `yoneda.map (j i) ≫ f` is étale. -/
theorem IsAlgebraicSpace.exists_affine_coproduct_atlas
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F) :
    ∃ (U : BigFppfOver B S hS)
      (f : yoneda.obj U ⟶ F)
      (I : Type u) (W : I → BigFppfOver B S hS) (j : ∀ i, W i ⟶ U)
      (e : (∐ fun i ↦ (BigFppfOver.toScheme B S hS).obj (W i)) ≅
        (BigFppfOver.toScheme B S hS).obj U),
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) f ∧
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) f ∧
      (∀ i, IsAffine ((BigFppfOver.toScheme B S hS).obj (W i))) ∧
      (∀ i, Sigma.ι (fun i ↦ (BigFppfOver.toScheme B S hS).obj (W i)) i ≫ e.hom =
        (BigFppfOver.toScheme B S hS).map (j i)) ∧
      (∀ i, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (j i))) ∧
      (∀ i, (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) (yoneda.map (j i) ≫ f)) ∧
      (∀ i, ∃ (V : S.Opens), IsAffineOpen V ∧
        ∀ y : (BigFppfOver.toScheme B S hS).obj (W i),
          ((BigFppfOver.toScheme B S hS).map (j i) ≫ B.inclusion.map U.hom) y ∈ V) := by
  obtain ⟨V, p, hpS, hpE⟩ := hF.exists_atlas
  obtain ⟨U, g, I, W, j, e, hgS, hgE, hW, hj, hjo, hV⟩ :=
    BigFppfOver.exists_affine_coproduct_cover B S hS V
  have : MorphismProperty.IsStableUnderComposition
      (@Surjective.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).IsStableUnderComposition :=
    MorphismProperty.IsStableUnderComposition.inverseImage _
  have : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf.IsStableUnderComposition :=
    (Space.isMultiplicative_presheaf_etale B S hS).toIsStableUnderComposition
  have hE := MorphismProperty.comp_mem _ _ _
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ g).2 hgE) hpE
  exact ⟨U, yoneda.map g ≫ p, I, W, j, e, MorphismProperty.comp_mem _ _ _
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ g).2 hgS) hpS, hE, hW, hj, hjo,
    fun i ↦ MorphismProperty.comp_mem _ _ _
      ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ (j i)).2
        (have := hjo i; inferInstance)) hE, hV⟩

/-- **Stacks 03FX.** An algebraic space over `S` has a surjective étale atlas that is a disjoint
union of affine schemes, each over an affine open of `S`. -/
@[stacks 03FX]
theorem IsAlgebraicSpace.exists_etale_surjective_coproduct_affine_cover
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F) :
    ∃ (U : BigFppfOver B S hS)
      (f : yoneda.obj U ⟶ F)
      (I : Type u) (Y : I → Scheme.{u})
      (e : (∐ Y) ≅ (BigFppfOver.toScheme B S hS).obj U),
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) f ∧
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) f ∧
      (∀ i, IsAffine (Y i)) ∧
      (∀ i, ∃ (V : S.Opens), IsAffineOpen V ∧
        ∀ y : Y i,
          (Sigma.ι Y i ≫ e.hom ≫ B.inclusion.map U.hom) y ∈ V) := by
  obtain ⟨U, f, I, W, j, e, hfS, hfE, hWaff, hje, -, -, hWover⟩ :=
    IsAlgebraicSpace.exists_affine_coproduct_atlas B S hS F hF
  refine ⟨U, f, I, fun i ↦ (BigFppfOver.toScheme B S hS).obj (W i), e, hfS, hfE, hWaff,
    fun i ↦ ?_⟩
  obtain ⟨A, hA, hAover⟩ := hWover i
  exact ⟨A, hA, fun y ↦ by rw [← Category.assoc, hje i]; exact hAover y⟩

end AlgebraicGeometry

end
