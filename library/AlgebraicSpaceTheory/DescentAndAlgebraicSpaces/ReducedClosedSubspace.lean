/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/ReducedClosedSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FactorThroughClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import SchemeTheory.ConstructionsOfSchemes.RelativeDifferentialStalk.PullbackMono

/-!
# The reduced closed subspace of an algebraic space

A closed set `T` of points of an algebraic space `X` over `S` carries a reduced closed subspace,
`AlgebraicGeometry.Space.reducedClosedSubspace`.

## Main results

* `AlgebraicGeometry.Space.relativelyRepresentable_diag_subfunctor`: a subfunctor of a presheaf
  with representable diagonal has representable diagonal.
* `AlgebraicGeometry.Space.isAlgebraicSpace_reducedClosedSubspace`: the reduced closed subspace is
  an algebraic space.
* `AlgebraicGeometry.Space.exists_lift_reducedClosedSubspace_iff_pointsMap_range_subset`: a
  morphism from a reduced algebraic space factors through the reduced closed subspace on `T` if and
  only if its image lies in `T`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A subfunctor of a presheaf with representable diagonal has representable diagonal. -/
theorem relativelyRepresentable_diag_subfunctor {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (W : Subfunctor F) (hF : yoneda.relativelyRepresentable (diag F)) :
    yoneda.relativelyRepresentable (diag W.toFunctor) := by
  refine CategoryTheory.Functor.relativelyRepresentable.diag_of_map_from_obj fun {a} g ↦ ?_
  intro b k
  obtain ⟨c, snd, fst, hsq⟩ :=
    Functor.relativelyRepresentable.of_diag hF (g ≫ W.ι) (k ≫ W.ι)
  exact ⟨c, snd, fst, IsPullback.of_comp_mono' W.ι hsq⟩

variable {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U : BigFppfOver B S hS}

/-- Let `φ : U ⟶ X` be a morphism from an object of the site and `T` a closed set of points of `X`.
A morphism `α : V ⟶ U` from a reduced scheme whose points lie over `T` factors through the reduced
closed subscheme of `U` on the preimage of `T`. -/
theorem mem_subschemePoints_atlasReducedSubscheme_of_isReduced (φ : yoneda.obj U ⟶ X)
    (T : Set (points B S hS X)) (hT : IsClosed T) {V : BigFppfOver B S hS}
    (hV : IsReduced ((BigFppfOver.toScheme B S hS).obj V)) (α : V ⟶ U)
    (hα : Set.range (pointsMap B S hS (yoneda.obj V) (yoneda.map α ≫ φ)) ⊆ T) :
    α ∈ (subschemePoints B S hS (atlasReducedSubscheme B S hS φ T hT)).obj (op V) := by
  have := hV
  have hrange : Set.range ((BigFppfOver.toScheme B S hS).map α).base ⊆
      ((atlasVanishingIdeal B S hS φ T hT).support :
        Set ((BigFppfOver.toScheme B S hS).obj U)) := by
    rw [coe_support_atlasVanishingIdeal]
    rintro y ⟨z, rfl⟩
    rw [mem_atlasPointSet_map_iff]
    exact hα ⟨_, rfl⟩
  obtain ⟨g, hg⟩ := (Scheme.IdealSheafData.exists_lift_subschemeι_iff_range_subset_support
    (atlasVanishingIdeal B S hS φ T hT) ((BigFppfOver.toScheme B S hS).map α)).2 hrange
  rw [mem_subschemePoints_iff]
  change (Subobject.mk (atlasVanishingIdeal B S hS φ T hT).subschemeι).Factors _
  rw [Subobject.mk_factors_iff]
  exact ⟨g, hg⟩

variable {φ : yoneda.obj U ⟶ X}

/-- The subspace of `X` that the reduced closed subscheme of a surjective étale chart defines is an
algebraic space over `S`. -/
theorem isAlgebraicSpace_reducedClosedSubspaceOfChart
    (hs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) φ)
    (he : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) φ)
    (hX : IsAlgebraicSpace B S hS X) (T : Set (points B S hS X)) (hT : IsClosed T) :
    IsAlgebraicSpace B S hS (reducedClosedSubspaceOfChart B S hS φ T hT).toFunctor where
  isSheaf := isSheaf_invariantSubspace B S hS hX.isSheaf _
    (isImmersion_arrow_atlasReducedSubscheme B S hS φ T hT)
  diagonal_representable := relativelyRepresentable_diag_subfunctor B S hS _
    hX.diagonal_representable
  exists_atlas := by
    obtain ⟨V, i, k, hks, hke, -, -, -⟩ := exists_reducedChart B S hS hs he T hT
    exact ⟨V, k, hks, hke⟩

/-- The reduced closed subspace of an algebraic space over `S` on a closed set of points is an
algebraic space over `S`. -/
theorem isAlgebraicSpace_reducedClosedSubspace (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X) (T : Set (points B S hS X)) (hT : IsClosed T) :
    IsAlgebraicSpace B S hS (reducedClosedSubspace B S hS X hX T hT).toFunctor :=
  isAlgebraicSpace_reducedClosedSubspaceOfChart B S hS
    (Classical.choose_spec (Classical.choose_spec hX.exists_atlas)).1
    (Classical.choose_spec (Classical.choose_spec hX.exists_atlas)).2 hX T hT

/-- Let `φ : U ⟶ X` be a surjective étale chart, `f : Y ⟶ X` a morphism with image in `T` and
`p : V ⟶ Y` a morphism from a reduced scheme such that `p ≫ f` factors through `φ`. Then `p ≫ f`
factors through the subspace that the reduced closed subscheme of `U` defines on `T`. -/
private theorem exists_lift_chart_reducedClosedSubspaceOfChart
    (hs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) φ)
    (he : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) φ)
    (T : Set (points B S hS X)) (hT : IsClosed T)
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : Y ⟶ X} {V : BigFppfOver B S hS}
    (hV : IsReduced ((BigFppfOver.toScheme B S hS).obj V)) {p : yoneda.obj V ⟶ Y} {α : V ⟶ U}
    (hpα : p ≫ f = yoneda.map α ≫ φ) (hf : Set.range (pointsMap B S hS Y f) ⊆ T) :
    ∃ g : yoneda.obj V ⟶ (reducedClosedSubspaceOfChart B S hS φ T hT).toFunctor,
      g ≫ (reducedClosedSubspaceOfChart B S hS φ T hT).ι = p ≫ f := by
  have hα : Set.range (pointsMap B S hS (yoneda.obj V) (yoneda.map α ≫ φ)) ⊆ T := by
    rw [← hpα, pointsMap_comp]
    exact (Set.range_comp_subset_range _ _).trans hf
  have hmem := mem_subschemePoints_atlasReducedSubscheme_of_isReduced B S hS φ T hT hV α hα
  rw [← Subfunctor.mem_obj_iff_exists, hpα, yonedaEquiv_yoneda_map_comp]
  rwa [← preimage_invariantSubspace B S hS hs (atlasReducedSubscheme B S hS φ T hT)
    (isInvariantSubscheme_atlasReducedSubscheme B S hS hs he T hT)] at hmem

/-- A morphism from a reduced algebraic space to `X` factors through the subspace that the reduced
closed subscheme of a surjective étale chart defines on a closed set `T` if and only if its image
lies in `T` (see [Stacks, Tag 03JJ]). -/
theorem exists_lift_reducedClosedSubspaceOfChart_iff_pointsMap_range_subset
    (hs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) φ)
    (he : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) φ)
    (hX : IsAlgebraicSpace B S hS X) (T : Set (points B S hS X)) (hT : IsClosed T)
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)
    (hred : HasEtaleLocalProperty B S hS Y (fun Z : Scheme.{u} ↦ IsReduced Z))
    (f : Y ⟶ X) :
    (∃ g : Y ⟶ (reducedClosedSubspaceOfChart B S hS φ T hT).toFunctor,
        g ≫ (reducedClosedSubspaceOfChart B S hS φ T hT).ι = f) ↔
      Set.range (pointsMap B S hS Y f) ⊆ T := by
  let Zs := reducedClosedSubspaceOfChart B S hS φ T hT
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨g, rfl⟩ x ⟨y, rfl⟩
    exact (range_pointsMap_ι_reducedClosedSubspaceOfChart B S hS hs he T hT).le
      ⟨pointsMap B S hS Y g y, (congrFun (pointsMap_comp B S hS Y g Zs.ι) y).symm⟩
  obtain ⟨V, p, α, hpα, hpSurj, hpEtale⟩ :=
    exists_surjective_etale_presentation_lift B S hS hY hX f U φ hs he
  obtain ⟨g₀, hg₀⟩ := exists_lift_chart_reducedClosedSubspaceOfChart B S hS hs he T hT
    ((exists_atlas_iff_forall_etale B S hS Y (fun Z : Scheme.{u} ↦ IsReduced Z) hY).1 hred
      V p hpEtale) hpα hf
  have hle : Subfunctor.range f ≤ Zs := by
    rintro A _ ⟨y, rfl⟩
    obtain ⟨yA, rfl⟩ := yonedaEquiv.surjective y
    refine mem_obj_of_surjective_etale B S hS hX.isSheaf Zs
      (isAlgebraicSpace_reducedClosedSubspaceOfChart B S hS hs he hX T hT).isSheaf
      (hpSurj.rep.snd yA) (hpSurj.property_snd yA) (hpEtale.property_snd yA) _ ?_
    have hkey : yoneda.map (hpSurj.rep.snd yA) ≫ yA ≫ f = (hpSurj.rep.fst yA ≫ g₀) ≫ Zs.ι := by
      rw [← reassoc_of% hpSurj.rep.w yA, Category.assoc, hg₀]
    rw [← yonedaEquiv_comp, yonedaEquiv_naturality, hkey]
    exact (Subfunctor.mem_obj_iff_exists Zs _).2 ⟨_, rfl⟩
  exact ⟨Subfunctor.lift f hle, Subfunctor.lift_ι _ _⟩

/-- A morphism from a reduced algebraic space factors through the reduced closed subspace on a
closed set `T` of points if and only if its image lies in `T` (see [Stacks, Tag 03JJ]). -/
theorem exists_lift_reducedClosedSubspace_iff_pointsMap_range_subset
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)
    (T : Set (points B S hS X)) (hT : IsClosed T)
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)
    (hred : HasEtaleLocalProperty B S hS Y (fun Z : Scheme.{u} ↦ IsReduced Z))
    (f : Y ⟶ X) :
    (∃ g : Y ⟶ (reducedClosedSubspace B S hS X hX T hT).toFunctor,
        g ≫ (reducedClosedSubspace B S hS X hX T hT).ι = f) ↔
      Set.range (pointsMap B S hS Y f) ⊆ T :=
  exists_lift_reducedClosedSubspaceOfChart_iff_pointsMap_range_subset B S hS
    (Classical.choose_spec (Classical.choose_spec hX.exists_atlas)).1
    (Classical.choose_spec (Classical.choose_spec hX.exists_atlas)).2 hX T hT hY hred f

end AlgebraicGeometry.Space

end
