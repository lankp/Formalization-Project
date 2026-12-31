/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleMorphisms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts

/-!
# Étale morphisms of algebraic spaces

Étaleness of a morphism of algebraic spaces over `S` can be tested on charts.

## Main results

* `AlgebraicGeometry.Space.isEtale_iff_exists_source_chart`,
  `AlgebraicGeometry.Space.isEtale_iff_exists_target_chart`,
  `AlgebraicGeometry.Space.isEtale_iff_exists_etale_chart_square`: the criteria on a chart of the
  source, on a chart of the target, and on a square of charts.
* `AlgebraicGeometry.Space.isEtale_comp`: a composite of étale morphisms is étale.
* `AlgebraicGeometry.Space.isEtale_of_isPullback`: a base change of an étale morphism is étale.
* `AlgebraicGeometry.Space.isEtale_of_isEtale_over`: a morphism between algebraic spaces étale over
  a third is étale.

## References

* [Stacks Project, Tag 03FS](https://stacks.math.columbia.edu/tag/03FS)
* [Stacks Project, Tag 03FT](https://stacks.math.columbia.edu/tag/03FT)
* [Stacks Project, Tag 03FU](https://stacks.math.columbia.edu/tag/03FU)
* [Stacks Project, Tag 03FV](https://stacks.math.columbia.edu/tag/03FV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Étaleness of morphisms of presheaves on the big fppf site of `S` is stable under base change. -/
private instance presheaf_etale_isStableUnderBaseChange :
    (MorphismProperty.inverseImage (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf.IsStableUnderBaseChange :=
  have := inverseImage_isStableUnderBaseChange B S hS
    AlgebraicGeometry.Etale.etale_isStableUnderBaseChange
  MorphismProperty.relative_isStableUnderBaseChange _

/-- Surjectivity of morphisms of presheaves on the big fppf site of `S` is stable under base change.
-/
private instance presheaf_surjective_isStableUnderBaseChange :
    (MorphismProperty.inverseImage (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf.IsStableUnderBaseChange :=
  have := inverseImage_isStableUnderBaseChange B S hS (inferInstance :
    MorphismProperty.IsStableUnderBaseChange (@AlgebraicGeometry.Surjective.{u}))
  MorphismProperty.relative_isStableUnderBaseChange _

/-- A composite of étale morphisms of presheaves on the big fppf site of `S` is étale. -/
@[stacks 03FT, stacks 0465 "the composition of two etale morphisms of algebraic spaces is etale"]
theorem isEtale_comp {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G} {g : G ⟶ H}
    (hf : IsEtale B S hS f) (hg : IsEtale B S hS g) : IsEtale B S hS (f ≫ g) :=
  fun _ _ hφ ↦ by simpa using hg _ _ (hf _ _ hφ)

/-- A morphism from a represented presheaf is étale as a morphism of algebraic spaces exactly when
its base changes along schemes are étale. -/
theorem isEtale_iff_presheaf_of_yoneda {U : BigFppfOver B S hS}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (g : yoneda.obj U ⟶ F) :
    IsEtale B S hS g ↔
      (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf g := by
  refine ⟨fun hg ↦ by simpa using hg U _ (presheaf_etale_id B S hS U), fun hg T φ hφ ↦ ?_⟩
  have hρ := prop_preimage_of_presheaf B S hS
    AlgebraicGeometry.Etale.etale_isStableUnderBaseChange φ hφ
  simpa using etale_comp_of_scheme B S hS (yoneda.preimage φ) g hρ hg

/-- A base change with represented source of an étale morphism from a represented presheaf is étale.
-/
theorem isEtale_of_isPullback_yoneda
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {R U : BigFppfOver B S hS}
    {g : yoneda.obj U ⟶ G} {f : F ⟶ G}
    {f' : yoneda.obj R ⟶ yoneda.obj U} {g' : yoneda.obj R ⟶ F}
    (sq : IsPullback f' g' g f) (hg : IsEtale B S hS g) : IsEtale B S hS g' :=
  (isEtale_iff_presheaf_of_yoneda B S hS g').2
    (MorphismProperty.IsStableUnderBaseChange.of_isPullback sq
      ((isEtale_iff_presheaf_of_yoneda B S hS g).1 hg))

/-- A morphism of algebraic spaces over `S` is étale if its composite with a surjective étale chart
of the source is étale. -/
private theorem isEtale_of_source_chart {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G)
    {P : BigFppfOver B S hS} (p : yoneda.obj P ⟶ F)
    (hp_surj : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf p)
    (hp_etale : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf p)
    (hpf : IsEtale B S hS (p ≫ f)) : IsEtale B S hS f := by
  intro T φ hφ
  obtain ⟨W, r, α, hcomm, hr_surj, hr_etale⟩ :=
    exists_surjective_etale_presentation_lift B S hS
      (isAlgebraicSpace_yoneda B S hS T) hF φ P p hp_surj hp_etale
  have := prop_preimage_of_presheaf B S hS
    (inferInstance :
      MorphismProperty.IsStableUnderBaseChange (@AlgebraicGeometry.Surjective.{u})) r hr_surj
  have := prop_preimage_of_presheaf B S hS
    AlgebraicGeometry.Etale.etale_isStableUnderBaseChange r hr_etale
  have hα : AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map α) :=
    etale_of_etale_charts B S hS (r ≫ φ) p (MorphismProperty.comp_mem _ r φ hr_etale hφ)
      hp_etale α hcomm.symm
  apply etale_of_comp_surjective_etale B S hS hG (yoneda.preimage r) (φ ≫ f)
  rw [← Category.assoc, yoneda.map_preimage, hcomm]
  exact etale_comp_of_scheme B S hS α (p ≫ f) hα
    ((isEtale_iff_presheaf_of_yoneda B S hS (p ≫ f)).1 hpf)

/-- A morphism of algebraic spaces over `S` is étale exactly when its composite with some surjective
étale chart of the source is étale. -/
@[stacks 03FS "condition (2)"]
theorem isEtale_iff_exists_source_chart {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) :
    IsEtale B S hS f ↔
      ∃ (U : BigFppfOver B S hS) (p : yoneda.obj U ⟶ F),
        (MorphismProperty.inverseImage
          (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf p ∧
        (MorphismProperty.inverseImage
          (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf p ∧
        IsEtale B S hS (p ≫ f) := by
  constructor
  · intro hf
    obtain ⟨U, p, hp_surj, hp_etale⟩ := hF.exists_atlas
    exact ⟨U, p, hp_surj, hp_etale,
      (isEtale_iff_presheaf_of_yoneda B S hS (p ≫ f)).2 (hf U p hp_etale)⟩
  · rintro ⟨U, p, hp_surj, hp_etale, hpf⟩
    exact isEtale_of_source_chart B S hS hF hG f p hp_surj hp_etale hpf

/-- A morphism of algebraic spaces over `S` is étale exactly when its base change along some
surjective étale chart of the target is étale. -/
@[stacks 03FS "condition (3)"]
theorem isEtale_iff_exists_target_chart {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) :
    IsEtale B S hS f ↔
      ∃ (V : BigFppfOver B S hS) (q : yoneda.obj V ⟶ G),
        (MorphismProperty.inverseImage
          (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf q ∧
        (MorphismProperty.inverseImage
          (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf q ∧
        IsEtale B S hS (pullback.snd f q) := by
  constructor
  · intro hf
    obtain ⟨V, q, hq_surj, hq_etale⟩ := hG.exists_atlas
    refine ⟨V, q, hq_surj, hq_etale, fun T η hη ↦ ?_⟩
    have hcomp := hf T (η ≫ pullback.fst f q) (MorphismProperty.comp_mem _ _ _ hη
      (MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback f q).flip hq_etale))
    rw [← yoneda.map_preimage (η ≫ pullback.snd f q)]
    refine (presheaf_yoneda_map_etale_iff B S hS _).2
      (etale_of_etale_charts B S hS _ q hcomp hq_etale _ ?_)
    rw [Functor.map_preimage, Category.assoc, Category.assoc, pullback.condition]
  · rintro ⟨V, q, hq_surj, hq_etale, hsnd⟩
    obtain ⟨W, w, hw_surj, hw_etale⟩ := (isAlgebraicSpace_pullback B S hS f q hF
      (isAlgebraicSpace_yoneda B S hS V) hG).exists_atlas
    have sq := (IsPullback.of_hasPullback f q).flip
    refine isEtale_of_source_chart B S hS hF hG f (w ≫ pullback.fst f q)
      (MorphismProperty.comp_mem _ _ _ hw_surj
        (MorphismProperty.IsStableUnderBaseChange.of_isPullback sq hq_surj))
      (MorphismProperty.comp_mem _ _ _ hw_etale
        (MorphismProperty.IsStableUnderBaseChange.of_isPullback sq hq_etale))
      ((isEtale_iff_presheaf_of_yoneda B S hS _).2 ?_)
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact MorphismProperty.comp_mem _ _ _ (hsnd W w hw_etale) hq_etale

/-- A morphism of algebraic spaces over `S` is étale exactly when it fits in a commutative square
with a surjective étale chart of the source, an étale chart of the target and an étale morphism of
schemes between them. -/
@[stacks 03FS "condition (4)"]
theorem isEtale_iff_exists_etale_chart_square {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) :
    IsEtale B S hS f ↔
      ∃ (U V : BigFppfOver B S hS) (p : yoneda.obj U ⟶ F) (q : yoneda.obj V ⟶ G) (α : U ⟶ V),
        p ≫ f = yoneda.map α ≫ q ∧
        (MorphismProperty.inverseImage
          (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf p ∧
        (MorphismProperty.inverseImage
          (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf p ∧
        (MorphismProperty.inverseImage
          (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf q ∧
        AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map α) := by
  constructor
  · intro hf
    obtain ⟨V, q, hq_surj, hq_etale⟩ := hG.exists_atlas
    obtain ⟨U, p, α, hcomm, hp_surj, hp_etale⟩ :=
      exists_surjective_etale_presentation_lift B S hS hF hG f V q hq_surj hq_etale
    exact ⟨U, V, p, q, α, hcomm, hp_surj, hp_etale, hq_etale,
      etale_of_etale_charts B S hS (p ≫ f) q (hf U p hp_etale) hq_etale α hcomm.symm⟩
  · rintro ⟨U, V, p, q, α, hcomm, hp_surj, hp_etale, hq_etale, hα⟩
    rw [isEtale_iff_exists_source_chart B S hS hF hG f]
    refine ⟨U, p, hp_surj, hp_etale, fun T r hr ↦ ?_⟩
    rw [hcomm]
    exact MorphismProperty.comp_mem _ r _ hr (etale_comp_of_scheme B S hS α q hα hq_etale)

/-- A base change of an étale morphism of algebraic spaces over `S` is étale. -/
@[stacks 03FU,
  stacks 0466 "the base change of an étale morphism of algebraic spaces is étale",
  sga "1 IX 1.3",
  stacks 0EPL "the projection to the source is étale"]
theorem isEtale_of_isPullback {X' X Z Y : AlgebraicSpaces B S hS}
    (p : X' ⟶ X) (f' : X' ⟶ Z) (f : X ⟶ Y) (g : Z ⟶ Y)
    (h : IsPullback p f' f g) (hf : IsEtale B S hS f.hom) :
    IsEtale B S hS f'.hom := by
  obtain ⟨U, u, hu_surj, hu_etale⟩ := X.property.exists_atlas
  obtain ⟨W, w, hw_surj, hw_etale⟩ := (isAlgebraicSpace_pullback B S hS u p.hom
    (isAlgebraicSpace_yoneda B S hS U) X'.property X.property).exists_atlas
  have sq := IsPullback.of_hasPullback u p.hom
  refine isEtale_of_source_chart B S hS X'.property Z.property f'.hom (w ≫ pullback.snd u p.hom)
    (MorphismProperty.comp_mem _ _ _ hw_surj
      (MorphismProperty.IsStableUnderBaseChange.of_isPullback sq hu_surj))
    (MorphismProperty.comp_mem _ _ _ hw_etale
      (MorphismProperty.IsStableUnderBaseChange.of_isPullback sq hu_etale))
    ((isEtale_iff_presheaf_of_yoneda B S hS _).2 ?_)
  rw [Category.assoc]
  exact MorphismProperty.comp_mem _ _ _ hw_etale
    (MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (sq.paste_vert (AlgebraicSpaces.isPullback_hom B S hS h)) (hf U u hu_etale))

/-- A morphism between two algebraic spaces étale over a common algebraic space is étale. -/
@[stacks 03FV, stacks 05W3 "a morphism over Z between algebraic spaces étale over Z is étale"]
theorem isEtale_of_isEtale_over {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (_hH : IsAlgebraicSpace B S hS H) (f : F ⟶ G) (g : F ⟶ H) (h : G ⟶ H)
    (hg : IsEtale B S hS g) (hh : IsEtale B S hS h) (hfg : f ≫ h = g) :
    IsEtale B S hS f := by
  obtain ⟨V, q, hqs, hqe⟩ := hG.exists_atlas
  obtain ⟨U, p, α, hcomm, hps, hpe⟩ :=
    exists_surjective_etale_presentation_lift B S hS hF hG f V q hqs hqe
  refine (isEtale_iff_exists_etale_chart_square B S hS hF hG f).2
    ⟨U, V, p, q, α, hcomm, hps, hpe, hqe, ?_⟩
  refine etale_of_etale_charts B S hS (p ≫ g) (q ≫ h) (hg U p hpe) (hh V q hqe) α ?_
  simpa only [Category.assoc, hfg] using congrArg (· ≫ h) hcomm.symm

end AlgebraicGeometry.Space

end
