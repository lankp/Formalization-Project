/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/Glueing/SpanOverBaseSeparated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs; the
glueing is Mathlib's pushout.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.LimitsOfSchemes.OpenImmersionPushout
public import SchemeTheory.MoreOnFlatness.Compactification.SeparatedTwoOpens

/-!
# Glueing two schemes over a base

Let `f : W ⟶ X` and `g : W ⟶ Y` be open immersions of schemes. Their pushout is `X` and `Y` glued
along `W`. This file gives properties of the pushout over a base `S`.

## Main results

* `AlgebraicGeometry.compactSpace_pushout`: quasi-compactness.
* `AlgebraicGeometry.locallyOfFiniteType_pushout_desc`: locally of finite type over `S`.
* `AlgebraicGeometry.isSeparated_pushout_desc`: separated over `S`, if `W` is closed in `X ×_S Y`.

## References

* [Stacks Project, Tag 0F3U](https://stacks.math.columbia.edu/tag/0F3U)
* [Stacks Project, Tag 01JA](https://stacks.math.columbia.edu/tag/01JA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A morphism is separated as soon as its source is covered by the images of two open immersions
which are separated over the base and whose fibre product over the base contains their intersection
as a closed subscheme. -/
theorem isSeparated_of_isOpenImmersion_cover {X S A B : Scheme.{u}} (f : X ⟶ S)
    (a : A ⟶ X) (b : B ⟶ X) [IsOpenImmersion a] [IsOpenImmersion b]
    (hcover : a.opensRange ⊔ b.opensRange = ⊤)
    [IsSeparated (a ≫ f)] [IsSeparated (b ≫ f)]
    (hab : IsClosedImmersion (pullback.mapDesc a b f)) : IsSeparated f := by
  have ha : a.isoOpensRange.hom ≫ a.opensRange.ι = a := Scheme.Hom.isoOpensRange_hom_ι a
  have hb : b.isoOpensRange.hom ≫ b.opensRange.ι = b := Scheme.Hom.isoOpensRange_hom_ι b
  have hs : ∀ {C : Scheme.{u}} (c : C ⟶ X) [IsOpenImmersion c] [IsSeparated (c ≫ f)],
      IsSeparated (c.opensRange.ι ≫ f) := by
    intro C c _ _
    have e : c.opensRange.ι ≫ f = c.isoOpensRange.inv ≫ c ≫ f := by simp
    rw [e]; infer_instance
  have hsa := hs a
  have hsb := hs b
  refine isSeparated_of_sup_eq_top_of_isClosedImmersion_mapDesc f a.opensRange b.opensRange
    hcover ?_
  set L := pullback.map a b a.opensRange.ι b.opensRange.ι
    a.isoOpensRange.hom b.isoOpensRange.hom (𝟙 X) (by simp [ha]) (by simp [hb]) with hL
  set R := pullback.map (a ≫ f) (b ≫ f) (a.opensRange.ι ≫ f) (b.opensRange.ι ≫ f)
    a.isoOpensRange.hom b.isoOpensRange.hom (𝟙 S)
    (by rw [Category.comp_id, ← Category.assoc, ha]) (by
      rw [Category.comp_id, ← Category.assoc, hb]) with hR
  have hLiso : IsIso L := by rw [hL]; infer_instance
  have hRiso : IsIso R := by rw [hR]; infer_instance
  have hcomm : L ≫ pullback.mapDesc a.opensRange.ι b.opensRange.ι f =
      pullback.mapDesc a b f ≫ R := by
    apply pullback.hom_ext <;>
      simp [hL, hR, pullback.mapDesc, pullback.map]
  have hiso : Arrow.mk (pullback.mapDesc a b f) ≅
      Arrow.mk (pullback.mapDesc a.opensRange.ι b.opensRange.ι f) :=
    Arrow.isoMk (asIso L) (asIso R) (by simpa using hcomm)
  exact (MorphismProperty.arrow_mk_iso_iff (P := @IsClosedImmersion) hiso).mp hab

variable {W X Y S : Scheme.{u}} (f : W ⟶ X) (g : W ⟶ Y) [IsOpenImmersion f] [IsOpenImmersion g]

/-- The glueing of two quasi-compact schemes along an open is quasi-compact. -/
theorem compactSpace_pushout [CompactSpace X] [CompactSpace Y] : CompactSpace ↥(pushout f g) := by
  rw [← isCompact_univ_iff, ← TopologicalSpace.Opens.coe_top,
    ← opensRange_pushout_inl_sup_opensRange_pushout_inr f g]
  exact (isCompact_range (pushout.inl f g).continuous).union
    (isCompact_range (pushout.inr f g).continuous)

variable {f g} {p : X ⟶ S} {q : Y ⟶ S} (h : f ≫ p = g ≫ q)

/-- The glueing of two schemes locally of finite type over `S` is locally of finite type over
`S`. -/
theorem locallyOfFiniteType_pushout_desc [LocallyOfFiniteType p] [LocallyOfFiniteType q] :
    LocallyOfFiniteType (pushout.desc p q h) := by
  have : IsZariskiLocalAtSource @LocallyOfFiniteType :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FiniteType)
  have key (i : WalkingSpan) :
      LocallyOfFiniteType (colimit.ι (span f g) i ≫ pushout.desc p q h) := by
    rw [pushout.desc, colimit.ι_desc]
    match i with
    | none => exact inferInstanceAs (LocallyOfFiniteType (f ≫ p))
    | some .left => exact inferInstanceAs (LocallyOfFiniteType p)
    | some .right => exact inferInstanceAs (LocallyOfFiniteType q)
  exact IsZariskiLocalAtSource.of_openCover (Scheme.IsLocallyDirected.openCover (span f g)) key

/-- The glueing of two schemes separated over `S` is separated over `S` if the common open is
closed in their fibre product over `S`. -/
theorem isSeparated_pushout_desc [IsSeparated p] [IsSeparated q]
    (hW : IsClosedImmersion (pullback.lift f g h)) : IsSeparated (pushout.desc p q h) := by
  obtain ⟨d, hd⟩ : ∃ d, d = pushout.desc p q h := ⟨_, rfl⟩
  have hp : pushout.inl f g ≫ d = p := by simp [hd]
  have hq : pushout.inr f g ≫ d = q := by simp [hd]
  rw [← hd]
  clear hd
  subst hp hq
  refine isSeparated_of_isOpenImmersion_cover d (pushout.inl f g) (pushout.inr f g)
    (opensRange_pushout_inl_sup_opensRange_pushout_inr f g) ?_
  have hfac : (isPullback_pushout_inl_inr f g).isoPullback.hom ≫
      pullback.mapDesc (pushout.inl f g) (pushout.inr f g) d = pullback.lift f g h := by
    apply pullback.hom_ext <;> simp [pullback.mapDesc, pullback.map]
  rw [← hfac] at hW
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) _ _).1 hW

end AlgebraicGeometry
