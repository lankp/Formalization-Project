/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/DescendingMorphisms/ClosedImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Affine

/-!
# Closed immersions descend to a finite stage

Let a scheme be the limit of a cofiltered diagram of quasi-compact and quasi-separated schemes with
affine transition morphisms. If a morphism over one stage is locally of finite type and becomes a
closed immersion after base change to the limit, then it is a closed immersion after base change to
some later stage.

## Main results

* `AlgebraicGeometry.exists_isClosedImmersion_baseChange_of_isLimit` descends a closed immersion
  from the limit to a finite stage.

## References

* [Stacks Project, Tag 01ZP](https://stacks.math.columbia.edu/tag/01ZP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u z q

namespace AlgebraicGeometry

/-! ### Surjectivity in a filtered colimit of algebras -/

/-- A ring map is surjective once its target is generated, as an algebra over its source, by a set
contained in its range. -/
private lemma surjective_of_adjoin_eq_top_of_subset_range {R A : Type*} [CommRing R]
    [CommRing A] (φ : R →+* A) {S : Set A} (hS : letI := φ.toAlgebra; Algebra.adjoin R S = ⊤)
    (hmem : ∀ y ∈ S, y ∈ φ.range) : Function.Surjective φ := by
  let := φ.toAlgebra
  let ψ : R →ₐ[R] A := IsScalarTower.toAlgHom _ _ _
  have hle : Algebra.adjoin R S ≤ ψ.range := Algebra.adjoin_le fun z hz ↦ hmem z hz
  rw [show Algebra.adjoin R S = ⊤ from hS, top_le_iff] at hle
  exact (_root_.AlgHom.range_eq_top ψ).mp hle

/-- In a morphism of directed diagrams of rings with surjective colimit, every element of a stage of
the target comes from the source at some later stage. -/
private lemma exists_map_mem_range_of_isColimit {α : Type v} [PartialOrder α]
    [IsDirected α (· ≤ ·)] [Nonempty α] {F G : α ⥤ CommRingCat.{u}} (η : F ⟶ G) {rF : Cocone F}
    {rG : Cocone G} [PreservesColimit F (forget CommRingCat)]
    [PreservesColimit G (forget CommRingCat)] (hrF : IsColimit rF) (hrG : IsColimit rG)
    (φ : rF.pt ⟶ rG.pt) (hcompat : ∀ a, η.app a ≫ rG.ι.app a = rF.ι.app a ≫ φ)
    (hφ : Function.Surjective φ.hom) (a : α) (x : G.obj a) :
    ∃ (b : α) (h : a ≤ b), (G.map (homOfLE h)).hom x ∈ (η.app b).hom.range := by
  obtain ⟨y, hy⟩ := hφ ((rG.ι.app a).hom x)
  obtain ⟨b, z, rfl⟩ := ring_colimit_surjective F rF hrF y
  obtain ⟨d, had, hbd⟩ := exists_ge_ge a b
  have hz : (rG.ι.app d).hom ((G.map (homOfLE had)).hom x -
      (G.map (homOfLE hbd)).hom ((η.app b).hom z)) = 0 := by
    have h := congrArg (fun q : F.obj b ⟶ rG.pt ↦ q.hom z) (hcompat b)
    rw [map_sub, sub_eq_zero, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      rG.w, rG.w, ← hy]
    exact h.symm
  obtain ⟨e, hde, he⟩ := ring_colimit_eventually_zero G rG hrG d _ hz
  refine ⟨e, had.trans hde, (F.map (homOfLE (hbd.trans hde))).hom z, ?_⟩
  rw [map_sub, sub_eq_zero, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← G.map_comp, ← G.map_comp] at he
  exact (NatTrans.naturality_apply η _ z).trans he.symm

/-- A morphism of directed diagrams of rings with surjective colimit, whose components are of finite
type and whose naturality squares are pushouts, is surjective at some stage. -/
private lemma exists_surjective_app_of_isColimit {α : Type v} [PartialOrder α]
    [IsDirected α (· ≤ ·)] [Nonempty α] (F G : α ⥤ CommRingCat.{u}) (η : F ⟶ G) (rF : Cocone F)
    (rG : Cocone G) [PreservesColimit F (forget CommRingCat)]
    [PreservesColimit G (forget CommRingCat)] (hrF : IsColimit rF) (hrG : IsColimit rG)
    (φ : rF.pt ⟶ rG.pt) (hcompat : ∀ a, η.app a ≫ rG.ι.app a = rF.ι.app a ≫ φ)
    (hφ : Function.Surjective φ.hom) (hft : ∀ a, (η.app a).hom.FiniteType)
    (hpush : ∀ (a b : α) (h : a ≤ b),
      IsPushout (F.map (homOfLE h)) (η.app a) (η.app b) (G.map (homOfLE h))) :
    ∃ a, Function.Surjective (η.app a).hom := by
  classical
  obtain ⟨a₀⟩ : Nonempty α := inferInstance
  let : Algebra (F.obj a₀) (G.obj a₀) := (η.app a₀).hom.toAlgebra
  have : Algebra.FiniteType (F.obj a₀) (G.obj a₀) := hft a₀
  obtain ⟨s, hs⟩ := this.out
  choose b hb hmem using exists_map_mem_range_of_isColimit η hrF hrG φ hcompat hφ a₀
  obtain ⟨d, hd⟩ := (insert a₀ (s.image b)).exists_le
  have h₀ : a₀ ≤ d := hd _ (Finset.mem_insert_self _ _)
  refine ⟨d, surjective_of_adjoin_eq_top_of_subset_range _
    (adjoin_image_eq_top_of_isPushout (hpush a₀ d h₀).flip s hs) ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hbd : b x ≤ d := hd _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem b hx))
  obtain ⟨z, hz⟩ := hmem x
  refine ⟨(F.map (homOfLE hbd)).hom z, (NatTrans.naturality_apply η _ z).trans ?_⟩
  rw [hz, ← ConcreteCategory.comp_apply, ← G.map_comp, homOfLE_comp]

/-! ### The affine case -/

/-- A morphism of affine schemes over a stage which is locally of finite type and becomes a closed
immersion over the limit is a closed immersion at some later stage. -/
private lemma exists_isClosedImmersion_affine_baseChange {I : Type v} [Category.{w} I]
    [IsCofiltered I] [EssentiallySmall.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    (i₀ : I) [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
    (X Y : Over (D.obj i₀)) [IsAffine X.left] [IsAffine Y.left] (f : X ⟶ Y)
    [LocallyOfFiniteType f.left]
    [IsClosedImmersion ((Over.pullback (c.π.app i₀)).map f).left] :
    ∃ (i : I) (g : i ⟶ i₀), IsClosedImmersion ((Over.pullback (D.map g)).map f).left := by
  obtain ⟨α, _, _, _, e, he⟩ := exists_directed_cofinal_over (I := I) i₀
  have : IsAffineHom (c.π.app i₀) := EventualLimit.isAffineHom_π_app D c hc i₀
  obtain ⟨hX⟩ := nonempty_isColimit_whisker_sections_baseChange D c hc i₀ X e
  obtain ⟨hY⟩ := nonempty_isColimit_whisker_sections_baseChange D c hc i₀ Y e
  have hlim : IsClosedImmersion (baseChangeMap (c.π.app i₀) X Y f) :=
    (baseChangeMap_prop_iff @IsClosedImmersion (c.π.app i₀) X Y f).2 inferInstance
  obtain ⟨a, ha⟩ := exists_surjective_app_of_isColimit _ _
    (Functor.whiskerLeft e
      (Functor.whiskerRight (NatTrans.op (baseChangeDiagramMap D i₀ f)) Scheme.Γ)) _ _ hY hX
    (baseChangeMap (c.π.app i₀) X Y f).appTop
    (fun a ↦ congrArg (fun q : (baseChangeCone D c i₀ X).pt ⟶
        (baseChangeDiagram D i₀ Y).obj (e.obj a).unop ↦ q.appTop)
      (baseChangeCone_π_isPullback D i₀ f c (e.obj a).unop).w)
    (Scheme.Hom.app_surjective _ ⊤ (isAffineOpen_top _))
    (fun a ↦ finiteType_appTop_baseChangeMap (D.map (e.obj a).unop.hom) f)
    (fun a b h ↦ isPushout_sections_baseChangeDiagramMap D i₀ f (e.map (homOfLE h)))
  exact ⟨_, (e.obj a).unop.hom, (baseChangeMap_prop_iff @IsClosedImmersion _ X Y f).1
    (IsClosedImmersion.of_surjective_of_isAffine _ ha)⟩

/-! ### Descending closed immersions -/

/-- If a morphism over a stage is locally of finite type and becomes a closed immersion over the
inverse limit, it becomes a closed immersion at a later stage. -/
@[stacks 01ZP]
theorem exists_isClosedImmersion_baseChange_of_isLimit
    {I : Type v} [Category.{w} I] [IsCofiltered I] [EssentiallySmall.{u} I]
    (D : I ⥤ Scheme.{u})
    [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
    (c : Cone D) (hc : IsLimit c) (i₀ : I)
    (X₀ Y₀ : Over (D.obj i₀)) (f₀ : X₀ ⟶ Y₀)
    [CompactSpace (D.obj i₀)] [QuasiSeparatedSpace (D.obj i₀)]
    [CompactSpace X₀.left] [QuasiSeparatedSpace X₀.left]
    [CompactSpace Y₀.left] [QuasiSeparatedSpace Y₀.left]
    [LocallyOfFiniteType f₀.left]
    [IsClosedImmersion ((Over.pullback (c.π.app i₀)).map f₀).left] :
    ∃ (i : I) (hi : i ⟶ i₀),
      IsClosedImmersion ((Over.pullback (D.map hi)).map f₀).left := by
  exact exists_prop_overPullback_of_le_isAffineHom @IsClosedImmersion @LocallyOfFiniteType
    (fun _ _ _ _ ↦ inferInstance) D c hc
    (fun i X Y f _ _ _ _ ↦ exists_isClosedImmersion_affine_baseChange D c hc i X Y f) i₀ X₀ Y₀ f₀
    inferInstance inferInstance

end AlgebraicGeometry
