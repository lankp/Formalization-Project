/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineHomTfae.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFinite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints

/-!
# Criteria for affine morphisms of algebraic spaces

## Main results

* `AlgebraicGeometry.Space.isAffineHom_iff_holdsOnAffineBaseChange`: a morphism is affine if and
  only if it is affine on affine base changes.
* `AlgebraicGeometry.Space.IsAffineHom.of_isPullback`: affine morphisms are stable under base
  change.
* `AlgebraicGeometry.Space.isAffineHom_of_presheaf`: a morphism whose represented base changes are
  affine is affine.
* `AlgebraicGeometry.Space.IsAffineHom.exists_zariskiCover`: an affine morphism is affine over some
  Zariski covering.
* `AlgebraicGeometry.Space.presheaf_isAffineHom_of_surjectiveEtaleChart`: a morphism is affine if it
  is affine over a surjective étale chart of the target and affine morphisms satisfy effective
  descent.

## References

* [Stacks Project, Tag 03WG](https://stacks.math.columbia.edu/tag/03WG)
* [Stacks Project, Tag 03WI](https://stacks.math.columbia.edu/tag/03WI)
-/
@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A morphism of algebraic spaces is affine if and only if it is affine on affine base changes. -/
theorem isAffineHom_iff_holdsOnAffineBaseChange (f : X ⟶ Y) :
    IsAffineHom B S hS f ↔
      HoldsOnAffineBaseChange B S hS @_root_.AlgebraicGeometry.IsAffineHom f := by
  refine ⟨fun h Z hZ g ↦ ?_, fun h Z g ↦ ?_⟩
  · obtain ⟨W, p, q, hpb⟩ := h ⟨Z, hZ⟩ g
    have := W.property
    exact ⟨W.obj, q, p, hpb, W.property, isAffineHom_of_isAffine _⟩
  · obtain ⟨W, p, q, hpb, hW, -⟩ := h Z.obj Z.property g
    exact ⟨⟨W, hW⟩, q, p, hpb⟩

/-- Affine morphisms of algebraic spaces are stable under base change. -/
@[stacks 03WI]
theorem IsAffineHom.of_isPullback {X' Y' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : X ⟶ Y} {g : Y' ⟶ Y} {k : X' ⟶ X} {f' : X' ⟶ Y'} (sq : IsPullback k f' f g)
    (hf : IsAffineHom B S hS f) : IsAffineHom B S hS f' :=
  (isAffineHom_iff_holdsOnAffineBaseChange f').2
    (((isAffineHom_iff_holdsOnAffineBaseChange f).1 hf).of_isPullback sq)

/-- **Stacks 03WG, (1) ⟹ (2).** A representable morphism of algebraic spaces whose represented base
changes are affine is affine. -/
theorem isAffineHom_of_presheaf {f : X ⟶ Y}
    (hf : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsAffineHom.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f) :
    IsAffineHom B S hS f :=
  (isAffineHom_iff_holdsOnAffineBaseChange f).2
    (HoldsOnAffineBaseChange.of_presheaf
      (fun p hp hZ ↦ by
        have := hp
        have := hZ
        exact isAffine_of_isAffineHom p) hf)

/-- **Stacks 03WG, (2) ⟹ (5).** An affine morphism of algebraic spaces is affine over the members of
some Zariski covering of its target. -/
theorem IsAffineHom.exists_zariskiCover {f : X ⟶ Y} (hY : IsAlgebraicSpace B S hS Y)
    (hf : IsAffineHom B S hS f) :
    ∃ (I : Type u) (U : I → Subfunctor Y), IsZariskiCover B S hS I U ∧
      ∀ i, IsAffineHom B S hS (pullback.snd f (U i).ι) :=
  ⟨PUnit.{u + 1}, fun _ ↦ ⊤, isZariskiCover_top hY,
    fun _ ↦ hf.of_isPullback (IsPullback.of_hasPullback _ _)⟩

/-- Suppose that affine morphisms of schemes satisfy effective descent along surjective étale
morphisms. Let `g : h_V ⟶ Y` be surjective and étale. If the represented base changes of `X ×_Y V ⟶
V` are affine, then `f` is representable with affine represented base changes. -/
theorem presheaf_isAffineHom_of_surjectiveEtaleChart
    (hdesc : IsEffectiveDescentAlongSurjectiveEtale B S hS
      (@_root_.AlgebraicGeometry.IsAffineHom.{u} : MorphismProperty Scheme.{u}))
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y}
    {V : BigFppfOver B S hS} {g : yoneda.obj V ⟶ Y}
    (hs : IsSurjective B S hS g) (he : IsEtale B S hS g)
    (hV : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsAffineHom.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f g)) :
    yoneda.relativelyRepresentable f ∧
      (MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.IsAffineHom.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf f := by
  have : MorphismProperty.RespectsIso
      (@_root_.AlgebraicGeometry.IsAffineHom.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hf := presheaf_of_surjectiveEtaleChart hdesc hX.isSheaf hY.isSheaf
    (presheafSurjective_of_isSurjective B S hS g
      (hY.diagonal_representable.of_diag g) hs)
    (presheaf_etale_of_isEtale B S hS he) hV
  exact ⟨hf.rep, hf⟩

end AlgebraicGeometry.Space

end
