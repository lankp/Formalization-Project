/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/DescendingMorphisms/Surjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import SchemeTheory.LimitsOfSchemes.Descending.ConstructibleImage
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.BaseChange

/-!
# Surjectivity descends to a finite stage

Let a scheme be the limit of a cofiltered diagram of schemes with affine transition morphisms. A
locally finitely presented morphism over one stage which becomes surjective after base change to the
limit is already surjective after base change to some later stage.

## Main results

* `AlgebraicGeometry.exists_surjective_baseChange_of_surjective_limitBaseChange` descends
  surjectivity from the inverse limit to a finite stage.

## References

* [Stacks Project, Tag 07RR](https://stacks.math.columbia.edu/tag/07RR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A base change of `f` is surjective if and only if every point of its target lies over a point
in the image of `f`. -/
private lemma surjective_baseChangeMap_iff {S T : Scheme.{u}} (g : T ⟶ S) {X Y : Over S}
    (f : X ⟶ Y) : Surjective (baseChangeMap g X Y f) ↔
      ∀ y : ↥(pullback g Y.hom), pullback.snd g Y.hom y ∈ Set.range f.left := by
  refine ⟨fun h y ↦ ?_, fun h ↦ ⟨fun y ↦ ?_⟩⟩
  · obtain ⟨x, rfl⟩ := h.surj y
    exact ⟨pullback.snd g X.hom x, by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, baseChangeMap_snd]⟩
  · obtain ⟨x, hx⟩ := h y
    obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback
      (baseChangeMap_isPullback g X Y f) y x hx.symm
    exact ⟨z, hz⟩

/-- Let `t : T ⟶ Y` be a morphism from a quasi-compact scheme to a scheme over a stage. If the base
change of `Y` to the limit does not meet the image of `t`, neither does that to some later stage. -/
private lemma exists_forall_snd_notMem_range {I : Type u} [Category.{u} I] [IsCofiltered I]
    (S : I ⥤ Scheme.{u}) [∀ {i j : I} (g : i ⟶ j), IsAffineHom (S.map g)]
    (c : Cone S) (hc : IsLimit c) (i₀ : I) (Y : Over (S.obj i₀)) {T : Scheme.{u}} [CompactSpace T]
    (t : T ⟶ Y.left)
    (h : ∀ y : ↥(pullback (c.π.app i₀) Y.hom), pullback.snd _ Y.hom y ∉ Set.range t) :
    ∃ a : Over i₀, ∀ y : ↥(pullback (S.map a.hom) Y.hom),
      pullback.snd _ Y.hom y ∉ Set.range t := by
  let T' : Over (S.obj i₀) := Over.mk (t ≫ Y.hom)
  let t' : T' ⟶ Y := Over.homMk t
  have : CompactSpace T'.left := ‹CompactSpace T›
  by_contra hns
  push Not at hns
  have : ∀ {a b : Over i₀} (g : a ⟶ b), IsAffineHom ((baseChangeDiagram S i₀ T').map g) :=
    fun g ↦ isAffineHom_baseChangeDiagram_map S i₀ T' g
  have := compactSpace_baseChangeDiagram_obj S i₀ T'
  have (a : Over i₀) : Nonempty ((baseChangeDiagram S i₀ T').obj a) := by
    obtain ⟨y, x, hx⟩ := hns a
    obtain ⟨z, -⟩ := Scheme.exists_preimage_of_isPullback
      (baseChangeMap_isPullback (S.map a.hom) T' Y t') y x hx.symm
    exact ⟨z⟩
  obtain ⟨p⟩ : Nonempty ↥(pullback (c.π.app i₀) T'.hom) :=
    Scheme.nonempty_of_isLimit _ _ (baseChangeConeIsLimit S hc i₀ T')
  refine h (baseChangeMap (c.π.app i₀) T' Y t' p) ⟨pullback.snd _ T'.hom p, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, baseChangeMap_snd]
  exact Scheme.Hom.comp_apply _ _ _

/-- A constructible subset of a quasi-compact scheme is a finite union of images of affine
schemes. -/
private lemma exists_finite_affine_iUnion_range_eq {Y : Scheme.{u}} [CompactSpace Y] {E : Set Y}
    (hE : Topology.IsLocallyConstructible E) :
    ∃ (J : Type u) (_ : Finite J) (T : J → Scheme.{u}) (t : ∀ j, T j ⟶ Y),
      (∀ j, CompactSpace (T j)) ∧ ⋃ j, Set.range (t j) = E := by
  let 𝒰 := Y.affineCover.finiteSubcover
  have hU (k : 𝒰.I₀) : ∃ (T : Scheme.{u}) (_ : IsAffine T) (_ : CompactSpace T) (t : T ⟶ 𝒰.X k),
      Set.range t = 𝒰.f k ⁻¹' E :=
    exists_affine_scheme_with_range
      (hE.preimage_of_isOpenEmbedding (𝒰.f k).isOpenEmbedding).isConstructible
  choose T _ hT t ht using hU
  refine ⟨𝒰.I₀, inferInstance, T, fun k ↦ t k ≫ 𝒰.f k, hT, ?_⟩
  simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, ht,
    Set.image_preimage_eq_inter_range, ← Set.inter_iUnion, 𝒰.iUnion_range, Set.inter_univ]

/-- If a morphism locally of finite presentation over a stage of a cofiltered inverse system becomes
surjective over the inverse limit, then it is surjective at some later stage. -/
@[stacks 07RR]
theorem exists_surjective_baseChange_of_surjective_limitBaseChange
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (S : I ⥤ Scheme.{u})
    [∀ {i j : I} (g : i ⟶ j), IsAffineHom (S.map g)]
    (c : Cone S) (hc : IsLimit c) (i₀ : I)
    (X₀ Y₀ : Over (S.obj i₀)) (f₀ : X₀ ⟶ Y₀)
    [CompactSpace (S.obj i₀)] [QuasiSeparatedSpace (S.obj i₀)]
    [CompactSpace X₀.left] [QuasiSeparatedSpace X₀.left]
    [CompactSpace Y₀.left] [QuasiSeparatedSpace Y₀.left]
    [LocallyOfFinitePresentation f₀.left]
    [Surjective ((Over.pullback (c.π.app i₀)).map f₀).left] :
    ∃ (i : I) (g : i ⟶ i₀),
      Surjective ((Over.pullback (S.map g)).map f₀).left := by
  have hE : Topology.IsLocallyConstructible (Set.range f₀.left)ᶜ :=
    (show Topology.IsLocallyConstructible (Set.range f₀.left) by
      simpa using f₀.left.isLocallyConstructible_image
        Topology.IsLocallyConstructible.univ).isConstructible.compl.isLocallyConstructible
  obtain ⟨J, _, T, t, _, ht⟩ := exists_finite_affine_iUnion_range_eq hE
  have hlim := (surjective_baseChangeMap_iff (c.π.app i₀) f₀).1
    ((baseChangeMap_prop_iff @Surjective _ X₀ Y₀ f₀).2 inferInstance)
  obtain ⟨a, ha⟩ := common_stage_of_finite i₀
    (fun a j ↦ ∀ y : ↥(pullback (S.map a.hom) Y₀.hom),
      pullback.snd _ Y₀.hom y ∉ Set.range (t j))
    (fun {a b} g j h y ↦ by
      have := h ((baseChangeDiagram S i₀ Y₀).map g y)
      rwa [← Scheme.Hom.comp_apply, baseChangeDiagram_map, baseChangeTransition_snd] at this)
    (fun j ↦ exists_forall_snd_notMem_range S c hc i₀ Y₀ (t j) fun y hy ↦
      (ht ▸ Set.mem_iUnion_of_mem j hy : _ ∈ (Set.range f₀.left)ᶜ) (hlim y))
  refine ⟨a.left, a.hom, (baseChangeMap_prop_iff @Surjective _ X₀ Y₀ f₀).1
    ((surjective_baseChangeMap_iff _ f₀).2 fun y ↦ ?_)⟩
  by_contra hy
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (ht.ge hy)
  exact ha j y hj

end AlgebraicGeometry
