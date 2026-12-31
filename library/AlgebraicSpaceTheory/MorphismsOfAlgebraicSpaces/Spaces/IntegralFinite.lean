/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IntegralFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Finite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks

/-!
# Properties of morphisms of algebraic spaces on affine base changes

Finite, integral and affine morphisms of algebraic spaces are defined by a property `Q` of their
base changes to affine schemes. This file treats an arbitrary `Q`.

## Main definitions

* `AlgebraicGeometry.Space.HoldsOnAffineBaseChange`: the base change to every affine scheme is
  affine and has `Q`.

## Main results

* `AlgebraicGeometry.Space.isIntegralHom_iff_holdsOnAffineBaseChange`,
  `AlgebraicGeometry.Space.isFinite_iff_holdsOnAffineBaseChange`: integral and finite morphisms are
  examples.
* `AlgebraicGeometry.Space.HoldsOnAffineBaseChange.of_isPullback`: the property is stable under base
  change.
* `AlgebraicGeometry.Space.HoldsOnAffineBaseChange.of_presheaf`: a representable morphism whose
  represented base changes have `Q` has the property.
* `AlgebraicGeometry.Space.HoldsOnAffineBaseChange.exists_etaleChart`,
  `AlgebraicGeometry.Space.HoldsOnAffineBaseChange.exists_zariskiCover`: the property on an étale
  chart and on a Zariski covering of the target.

## References

* [Stacks Project, Tag 03ZP](https://stacks.math.columbia.edu/tag/03ZP)
* [Stacks Project, Tag 03ZQ](https://stacks.math.columbia.edu/tag/03ZQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism `f : X ⟶ Y` of presheaves has the property `Q` on affine base changes if its base
change to each affine scheme `Z` is an affine scheme whose projection to `Z` has `Q`. -/
abbrev HoldsOnAffineBaseChange (Q : MorphismProperty Scheme.{u})
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) : Prop :=
  ∀ (Z : BigFppfOver B S hS),
    IsAffine ((BigFppfOver.toScheme B S hS).obj Z) →
    ∀ (g : yoneda.obj Z ⟶ Y),
      ∃ (W : BigFppfOver B S hS) (p : W ⟶ Z) (q : yoneda.obj W ⟶ X),
        IsPullback q (yoneda.map p) f g ∧
          IsAffine ((BigFppfOver.toScheme B S hS).obj W) ∧
          Q ((BigFppfOver.toScheme B S hS).map p)

variable {B S hS}

/-- A morphism is integral if and only if it is integral on affine base changes. -/
theorem isIntegralHom_iff_holdsOnAffineBaseChange
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) :
    IsIntegralHom B S hS f ↔
      HoldsOnAffineBaseChange B S hS @_root_.AlgebraicGeometry.IsIntegralHom f :=
  Iff.rfl

/-- A morphism is finite if and only if it is finite on affine base changes. -/
theorem isFinite_iff_holdsOnAffineBaseChange
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) :
    IsFinite B S hS f ↔
      HoldsOnAffineBaseChange B S hS @_root_.AlgebraicGeometry.IsFinite f := by
  refine ⟨fun h Z hZ g ↦ ?_, fun h Z hZ g ↦ ?_⟩
  · obtain ⟨W, p, q, hW, hQ, hpb⟩ := h Z hZ g
    exact ⟨W, p, q, hpb, hW, hQ⟩
  · obtain ⟨W, p, q, hpb, hW, hQ⟩ := h Z hZ g
    exact ⟨W, p, q, hW, hQ, hpb⟩

/-- The source of an integral morphism of schemes with affine target is affine. -/
@[ega "II 6.1.2" "affine base"]
theorem isAffine_of_isIntegralHom {Z W : Scheme.{u}} (p : W ⟶ Z)
    (hp : _root_.AlgebraicGeometry.IsIntegralHom p) (hZ : IsAffine Z) : IsAffine W :=
  isAffine_of_isAffineHom p

/-- The source of a finite morphism of schemes with affine target is affine. -/
theorem isAffine_of_isFinite {Z W : Scheme.{u}} (p : W ⟶ Z)
    (hp : _root_.AlgebraicGeometry.IsFinite p) (hZ : IsAffine Z) : IsAffine W :=
  isAffine_of_isAffineHom p

/-- Integral morphisms of schemes are Zariski local on the target. See also [SGA, 4 IV 8.5.5]. -/
theorem isZariskiLocalAtTarget_isIntegralHom :
    IsZariskiLocalAtTarget (@_root_.AlgebraicGeometry.IsIntegralHom.{u}) :=
  @HasAffineProperty.instIsZariskiLocalAtTarget _ _
    _root_.AlgebraicGeometry.IsIntegralHom.hasAffineProperty

/-- Finite morphisms of schemes are Zariski local on the target. -/
@[ega "II 6.3.10"]
theorem isZariskiLocalAtTarget_isFinite :
    IsZariskiLocalAtTarget (@_root_.AlgebraicGeometry.IsFinite.{u}) := by
  rw [_root_.AlgebraicGeometry.IsFinite.eq_inf]
  have h₁ := isZariskiLocalAtTarget_isIntegralHom.{u}
  have h₂ : IsZariskiLocalAtTarget (@LocallyOfFiniteType.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.FiniteType)
  exact .inf _ _

variable {Q : MorphismProperty Scheme.{u}} {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The property `Q` on affine base changes is stable under base change. -/
theorem HoldsOnAffineBaseChange.of_isPullback
    {X' Y' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y} {g : Y' ⟶ Y}
    {k : X' ⟶ X} {f' : X' ⟶ Y'} (sq : IsPullback k f' f g)
    (hf : HoldsOnAffineBaseChange B S hS Q f) :
    HoldsOnAffineBaseChange B S hS Q f' := by
  intro Z hZ h
  obtain ⟨W, p, q, hpb, hW, hQ⟩ := hf Z hZ (h ≫ g)
  exact ⟨W, p, _, IsPullback.of_right' hpb sq, hW, hQ⟩

/-- **Stacks 03ZQ, (1) ⟹ (2).** Suppose that a morphism of schemes with `Q` and affine target has
affine source. If the represented base changes of `f` have `Q`, then `f` has `Q` on affine base
changes. -/
theorem HoldsOnAffineBaseChange.of_presheaf
    (hQaff : ∀ {Z W : Scheme.{u}} (p : W ⟶ Z), Q p → IsAffine Z → IsAffine W)
    {f : X ⟶ Y}
    (hf : (MorphismProperty.inverseImage Q (BigFppfOver.toScheme B S hS)).presheaf f) :
    HoldsOnAffineBaseChange B S hS Q f := fun _ hZ g ↦
  ⟨hf.rep.pullback g, hf.rep.snd g, hf.rep.fst g, hf.rep.isPullback g,
    hQaff _ (hf.property_snd g) hZ, hf.property_snd g⟩

/-- **Stacks 03ZQ, (2) ⟹ (3).** If `f` has `Q` on affine base changes, then so does its base change
to some surjective étale chart of the target. -/
theorem HoldsOnAffineBaseChange.exists_etaleChart {f : X ⟶ Y}
    (hY : IsAlgebraicSpace B S hS Y) (hf : HoldsOnAffineBaseChange B S hS Q f) :
    ∃ (U : BigFppfOver B S hS) (g : yoneda.obj U ⟶ Y),
      (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf g ∧
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf g ∧
      HoldsOnAffineBaseChange B S hS Q (pullback.snd f g) := by
  obtain ⟨U, g, hsurj, hetale⟩ := hY.exists_atlas
  exact ⟨U, g, hsurj, hetale, hf.of_isPullback (IsPullback.of_hasPullback f g)⟩

/-- **Stacks 03ZQ, (2) ⟹ (4).** If `f` has `Q` on affine base changes, then so do its base changes
to the members of some Zariski covering of the target. -/
theorem HoldsOnAffineBaseChange.exists_zariskiCover {f : X ⟶ Y}
    (hY : IsAlgebraicSpace B S hS Y) (hf : HoldsOnAffineBaseChange B S hS Q f) :
    ∃ (I : Type u) (U : I → Subfunctor Y),
      IsZariskiCover B S hS I U ∧
        ∀ i, HoldsOnAffineBaseChange B S hS Q (pullback.snd f (U i).ι) :=
  ⟨PUnit.{u + 1}, fun _ ↦ ⊤, isZariskiCover_top hY,
    fun _ ↦ hf.of_isPullback (IsPullback.of_hasPullback _ _)⟩

end AlgebraicGeometry.Space

end
