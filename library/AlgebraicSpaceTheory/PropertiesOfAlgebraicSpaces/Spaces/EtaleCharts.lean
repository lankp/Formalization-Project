/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.CategoryTheory.Sites.Subcanonical
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import Preliminaries.Categories.Pullback
public import SchemeTheory.Descent.SurjectiveEtaleDescent

/-!
# Étale charts of an algebraic space

An étale chart of a presheaf `F` on the big fppf site of `S` is a morphism `yoneda.obj U ⟶ F` whose
base changes along schemes are étale.

## Main results

* `AlgebraicGeometry.Space.etale_comp_of_scheme`: an étale morphism followed by an étale chart is an
  étale chart.
* `AlgebraicGeometry.Space.etale_of_etale_charts`: a morphism between two étale charts is étale.
* `AlgebraicGeometry.Space.etale_of_comp_surjective_etale`: being an étale chart descends along a
  surjective étale morphism.
* `AlgebraicGeometry.Space.exists_surjective_etale_presentation_lift`: a surjective étale chart of
  the target of a morphism lifts to one of the source.

## References

* [Stacks Project, Tag 03EC](https://stacks.math.columbia.edu/tag/03EC)
* [Stacks Project, Tag 02X1](https://stacks.math.columbia.edu/tag/02X1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [instance] preservesLimitsOfShape_walkingCospan_toScheme

/-- The property of morphisms of the site given by a property of morphisms of schemes stable under
base change is stable under base change. -/
theorem inverseImage_isStableUnderBaseChange {P : MorphismProperty Scheme.{u}}
    (hP : P.IsStableUnderBaseChange) :
    (P.inverseImage (BigFppfOver.toScheme B S hS)).IsStableUnderBaseChange :=
  ⟨fun hsq hg ↦ hP.of_isPullback (hsq.map (BigFppfOver.toScheme B S hS)) hg⟩

/-- The property of morphisms of the site given by a property of morphisms of schemes stable under
composition is stable under composition. -/
theorem inverseImage_isStableUnderComposition {P : MorphismProperty Scheme.{u}}
    (hP : P.IsStableUnderComposition) :
    (P.inverseImage (BigFppfOver.toScheme B S hS)).IsStableUnderComposition :=
  MorphismProperty.IsStableUnderComposition.inverseImage _

/-- Étaleness of morphisms of the site is stable under base change. -/
private theorem etale_presheaf_isStableUnderBaseChange :
    (MorphismProperty.inverseImage (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).IsStableUnderBaseChange :=
  inverseImage_isStableUnderBaseChange B S hS AlgebraicGeometry.Etale.etale_isStableUnderBaseChange

/-- A morphism between represented presheaves with a property `P` stable under base change comes
from a morphism of schemes with `P`. -/
theorem prop_preimage_of_presheaf {P : MorphismProperty Scheme.{u}}
    (hP : P.IsStableUnderBaseChange) {U V : BigFppfOver B S hS}
    (r : yoneda.obj U ⟶ yoneda.obj V)
    (h : (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf r) :
    P ((BigFppfOver.toScheme B S hS).map (yoneda.preimage r)) :=
  (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS P (yoneda.preimage r)).1
    (by rw [yoneda.map_preimage]; exact h)

/-- A morphism of the site is étale after Yoneda exactly when the morphism of schemes is étale. -/
theorem presheaf_yoneda_map_etale_iff {U V : BigFppfOver B S hS} (φ : U ⟶ V) :
    (MorphismProperty.inverseImage (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map φ) ↔
      AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map φ) :=
  BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ φ

/-- The identity of a represented presheaf is étale. -/
theorem presheaf_etale_id (T : BigFppfOver B S hS) :
    (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (𝟙 (yoneda.obj T)) := by
  simpa using (presheaf_yoneda_map_etale_iff B S hS (𝟙 T)).2 inferInstance

/-- An étale morphism of the big fppf site of `S` followed by an étale chart is an étale chart. -/
@[stacks 03EC "composition"]
theorem etale_comp_of_scheme {U U' : BigFppfOver B S hS}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : U ⟶ U') (g : yoneda.obj U' ⟶ F)
    (hf : AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map f))
    (hg : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf g) :
    (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map f ≫ g) := by
  have := etale_presheaf_isStableUnderBaseChange B S hS
  exact MorphismProperty.comp_mem _ _ _ ((presheaf_yoneda_map_etale_iff B S hS f).2 hf) hg

/-- A morphism of the big fppf site of `S` between two étale charts of a presheaf is an étale
morphism of schemes. -/
@[stacks 03EC "morphism_between_charts"]
theorem etale_of_etale_charts {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U U' : BigFppfOver B S hS}
    (φ : yoneda.obj U ⟶ F) (φ' : yoneda.obj U' ⟶ F)
    (hφ : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ)
    (hφ' : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ')
    (χ : U ⟶ U') (hχ : yoneda.map χ ≫ φ' = φ) :
    AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map χ) := by
  let T := BigFppfOver.toScheme B S hS
  have hsnd : AlgebraicGeometry.Etale (T.map (hφ'.rep.snd φ)) :=
    hφ'.property φ (yoneda.map (hφ'.rep.fst' φ)) (hφ'.rep.snd φ) (hφ'.rep.isPullback' φ)
  have hfst : AlgebraicGeometry.Etale (T.map (hφ'.rep.fst' φ)) :=
    hφ.property φ' (yoneda.map (hφ'.rep.snd φ)) (hφ'.rep.fst' φ) (hφ'.rep.isPullback' φ).flip
  have hcomm : yoneda.map χ ≫ φ' = yoneda.map (𝟙 U) ≫ φ := by simpa using hχ
  have hsection : hφ'.rep.lift' χ (𝟙 U) hcomm ≫ hφ'.rep.snd φ = 𝟙 U :=
    hφ'.rep.lift'_snd _ _ _
  have hprojection : hφ'.rep.lift' χ (𝟙 U) hcomm ≫ hφ'.rep.fst' φ = χ :=
    hφ'.rep.lift'_fst _ _ _
  have hlift : AlgebraicGeometry.Etale (T.map (hφ'.rep.lift' χ (𝟙 U) hcomm)) := by
    refine MorphismProperty.of_postcomp
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u}) _
      (T.map (hφ'.rep.snd φ)) hsnd ?_
    rw [← T.map_comp, hsection, T.map_id]
    infer_instance
  rw [← hprojection, T.map_comp]
  infer_instance

/-- If `χ` is a surjective étale morphism of the big fppf site of `S` and `yoneda.map χ ≫ φ'` is an
étale chart of an algebraic space, then `φ'` is an étale chart. -/
@[stacks 03EC "descent_from_chart"]
theorem etale_of_comp_surjective_etale {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) {U U' : BigFppfOver B S hS} (χ : U ⟶ U')
    [AlgebraicGeometry.Surjective ((BigFppfOver.toScheme B S hS).map χ)]
    [AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map χ)]
    (φ' : yoneda.obj U' ⟶ X)
    (hφ : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map χ ≫ φ')) :
    (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ' := by
  set q := BigFppfOver.toScheme B S hS
  have hrep : yoneda.relativelyRepresentable φ' :=
    (Functor.relativelyRepresentable.diag_iff).1 hX.diagonal_representable φ'
  have := etale_presheaf_isStableUnderBaseChange B S hS
  refine MorphismProperty.relative_of_snd hrep fun A g ↦ ?_
  have hpb := IsPullback.of_hasPullback (hrep.fst' g) χ
  have hcomp : IsPullback (yoneda.map (pullback.snd (hrep.fst' g) χ))
      (yoneda.map (pullback.fst (hrep.fst' g) χ) ≫ yoneda.map (hrep.snd g))
      (yoneda.map χ ≫ φ') g :=
    (hpb.map yoneda).flip.paste_vert (by rw [hrep.map_fst' g]; exact hrep.isPullback g)
  have : AlgebraicGeometry.Surjective (q.map (pullback.fst (hrep.fst' g) χ)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (hpb.map q).flip
      (show AlgebraicGeometry.Surjective (q.map χ) from inferInstance)
  have : AlgebraicGeometry.Etale (q.map (pullback.fst (hrep.fst' g) χ)) :=
    AlgebraicGeometry.Etale.etale_isStableUnderBaseChange.of_isPullback (hpb.map q).flip
      (show AlgebraicGeometry.Etale (q.map χ) from inferInstance)
  have : AlgebraicGeometry.Etale (q.map (pullback.fst (hrep.fst' g) χ) ≫ q.map (hrep.snd g)) := by
    rw [← Functor.map_comp]
    exact hφ.property g (yoneda.map (pullback.snd (hrep.fst' g) χ))
      (pullback.fst (hrep.fst' g) χ ≫ hrep.snd g) hcomp
  exact DCAG.Etale.etale_of_comp_surjective_etale
    (q.map (pullback.fst (hrep.fst' g) χ)) (q.map (hrep.snd g))

/-- Let `a : F ⟶ G` be a morphism of algebraic spaces and `q` a surjective étale chart of `G`.  Then
`F` has a surjective étale chart whose composite with `a` factors through `q`. -/
@[stacks 02X1]
theorem exists_surjective_etale_presentation_lift
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (_hG : IsAlgebraicSpace B S hS G)
    (a : F ⟶ G) (V : BigFppfOver B S hS) (q : yoneda.obj V ⟶ G)
    (hq_surjective : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q)
    (hq_etale : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q) :
    ∃ (U : BigFppfOver B S hS) (p : yoneda.obj U ⟶ F) (α : U ⟶ V),
      p ≫ a = yoneda.map α ≫ q ∧
      (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf p ∧
      (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf p := by
  set QSurjective := MorphismProperty.inverseImage
    (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS) with hQS
  set QEtale := MorphismProperty.inverseImage
    (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS) with hQE
  have : QSurjective.IsStableUnderBaseChange :=
    inverseImage_isStableUnderBaseChange B S hS inferInstance
  have : QEtale.IsStableUnderBaseChange := etale_presheaf_isStableUnderBaseChange B S hS
  obtain ⟨W, t, ht_surjective, ht_etale⟩ := hF.exists_atlas
  obtain ⟨U, αW, fst, hpb⟩ := hq_etale.1 (t ≫ a)
  refine ⟨U, yoneda.map αW ≫ t, yoneda.preimage fst, ?_, ?_, ?_⟩
  · simpa only [yoneda.map_preimage, Category.assoc] using hpb.w.symm
  · exact MorphismProperty.comp_mem QSurjective.presheaf _ _
      (MorphismProperty.relative_map (F := yoneda)
        (hq_surjective.2 (t ≫ a) fst αW hpb)) ht_surjective
  · exact MorphismProperty.comp_mem QEtale.presheaf _ _
      (MorphismProperty.relative_map (F := yoneda)
        (hq_etale.2 (t ≫ a) fst αW hpb)) ht_etale

end AlgebraicGeometry.Space

end
