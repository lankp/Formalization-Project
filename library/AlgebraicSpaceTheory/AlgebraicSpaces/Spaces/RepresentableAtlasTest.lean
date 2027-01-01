/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentableAtlasTest.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# Testing a representable morphism on a chart

Let `P` be a property of morphisms of schemes that is fppf local on the target.  Every represented
base change of a representable morphism `f : G ⟶ F` of presheaves on the big fppf site of a scheme
`S` has `P` as soon as one of them, along a surjective étale morphism `h_U ⟶ F`, has it.

## Main results

* `AlgebraicGeometry.presheaf_inverseImage_iff_atlas_snd`: a property that is fppf local on the
  target can be tested on one étale chart of the target ([Stacks, Tag 02WZ]).
* `AlgebraicGeometry.Space.presheaf_of_etale_cover`: the same if each represented base change has
  `P` after a further surjective étale base change.
* `AlgebraicGeometry.Space.property_of_isPullback_of_isPullback`: two objects that represent the
  same base change have the same properties.

## References

* [Stacks Project, Tag 02WZ](https://stacks.math.columbia.edu/tag/02WZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Two morphisms of the site that represent the base change of a morphism of presheaves along the
same `g : h_a ⟶ Y` have the same properties, as morphisms of schemes. -/
theorem property_of_isPullback_of_isPullback {Q : MorphismProperty Scheme.{u}} [Q.RespectsIso]
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y} {a : BigFppfOver B S hS}
    {g : yoneda.obj a ⟶ Y} {b₁ b₂ : BigFppfOver B S hS} {u₁ : b₁ ⟶ a} {u₂ : b₂ ⟶ a}
    {α₁ : yoneda.obj b₁ ⟶ X} {α₂ : yoneda.obj b₂ ⟶ X}
    (h₁ : IsPullback α₁ (yoneda.map u₁) f g) (h₂ : IsPullback α₂ (yoneda.map u₂) f g)
    (hu : Q ((BigFppfOver.toScheme B S hS).map u₂)) :
    Q ((BigFppfOver.toScheme B S hS).map u₁) := by
  have he : (h₁.isoIsPullback _ _ h₂).hom ≫ yoneda.map u₂ = yoneda.map u₁ :=
    h₁.isoIsPullback_hom_snd _ _ h₂
  have he' : (yoneda.preimageIso (h₁.isoIsPullback _ _ h₂)).hom ≫ u₂ = u₁ :=
    yoneda.map_injective (by simp [he])
  refine (Q.arrow_mk_iso_iff (Arrow.isoMk
    ((BigFppfOver.toScheme B S hS).mapIso (yoneda.preimageIso (h₁.isoIsPullback _ _ h₂)))
      (Iso.refl _) ?_)).2 hu
  simpa [← Functor.map_comp] using congrArg (BigFppfOver.toScheme B S hS).map he'

/-- Let `Q` be a property of morphisms of schemes that is fppf local on the target, and `f` a
representable morphism of presheaves.  If each represented base change of `f` has `Q` after a
further surjective étale base change, then it has `Q`. -/
theorem presheaf_of_etale_cover (Q : MorphismProperty Scheme.{u})
    [MorphismProperty.IsLocalAtTarget Q Scheme.fppfPrecoverage]
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    (hf : yoneda.relativelyRepresentable f)
    (h : ∀ (a : BigFppfOver B S hS) (g : yoneda.obj a ⟶ Y),
      ∃ (b : BigFppfOver B S hS) (c : b ⟶ a),
        Surjective ((BigFppfOver.toScheme B S hS).map c) ∧
        Etale ((BigFppfOver.toScheme B S hS).map c) ∧
        Q ((BigFppfOver.toScheme B S hS).map (hf.snd (yoneda.map c ≫ g)))) :
    (MorphismProperty.presheaf (Q.inverseImage (BigFppfOver.toScheme B S hS))) f := by
  have : (Q.inverseImage (BigFppfOver.toScheme B S hS)).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage _ _
  refine MorphismProperty.relative_of_snd hf fun a g ↦ ?_
  obtain ⟨b, c, hsurj, hetale, hQ⟩ := h a g
  have hD : IsPullback (Limits.pullback.fst (hf.snd g) c) (Limits.pullback.snd (hf.snd g) c)
      (hf.snd g) c := IsPullback.of_hasPullback _ _
  have hsnd : Q ((BigFppfOver.toScheme B S hS).map (Limits.pullback.snd (hf.snd g) c)) :=
    property_of_isPullback_of_isPullback B S hS
      ((yoneda.map_isPullback hD).paste_horiz (hf.isPullback g))
      (hf.isPullback (yoneda.map c ≫ g)) hQ
  have : Etale ((BigFppfOver.toScheme B S hS).map c) := hetale
  have : Surjective ((BigFppfOver.toScheme B S hS).map c) := hsurj
  change Q ((BigFppfOver.toScheme B S hS).map (hf.snd g))
  refine MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd
    (K := Scheme.fppfPrecoverage)
    (Scheme.Hom.singleton_mem_fppfPrecoverage ((BigFppfOver.toScheme B S hS).map c)) ?_
  intro V gg _ hgg
  cases hgg
  have hDS := (BigFppfOver.toScheme B S hS).map_isPullback hD
  rw [← hDS.isoPullback_inv_snd, Q.cancel_left_of_respectsIso]
  exact hsnd

end Space

/-- **Stacks 02WZ.** Let `P` be a property of morphisms of schemes that is stable under base change
and fppf local on the target, `f : G ⟶ F` a representable morphism of presheaves on the big fppf
site of `S`, and `q : h_U ⟶ F` surjective and étale.  Every represented base change of `f` has `P`
if and only if the base change along `q` has it. -/
@[stacks 02WZ]
theorem presheaf_inverseImage_iff_atlas_snd
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] [P.IsLocalAtTarget Scheme.fppfPrecoverage]
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : G ⟶ F) (hf : yoneda.relativelyRepresentable f)
    (U : BigFppfOver B S hS) (q : yoneda.obj U ⟶ F)
    (hq_surj : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) q)
    (hq_etale : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) q) :
    (MorphismProperty.presheaf
      (P.inverseImage (BigFppfOver.toScheme B S hS))) f ↔
      P ((BigFppfOver.toScheme B S hS).map (hf.snd q)) := by
  refine ⟨fun h ↦ h.property_snd q, fun h ↦ Space.presheaf_of_etale_cover B S hS P hf fun a g ↦ ?_⟩
  have hq := hq_surj.rep
  have sq := hq.isPullback g
  refine ⟨hq.pullback g, hq.snd g, hq_surj.property g _ _ sq, hq_etale.property g _ _ sq, ?_⟩
  have hbase : yoneda.map (hq.fst' g) ≫ q = yoneda.map (hq.snd g) ≫ g := by
    rw [hq.map_fst', hq.w g]
  have hD := IsPullback.of_hasPullback (hf.snd q) (hq.fst' g)
  have sq' := (yoneda.map_isPullback hD).paste_horiz (hf.isPullback q)
  rw [hbase] at sq'
  exact Space.property_of_isPullback_of_isPullback B S hS (hf.isPullback _) sq'
    (P.of_isPullback ((BigFppfOver.toScheme B S hS).map_isPullback hD) h)

end AlgebraicGeometry
