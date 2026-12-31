/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IntegralUniversallyClosed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineFlatChartDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedRepresentable
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion

/-!
# Integral morphisms are the affine universally closed ones

## Main results

* `AlgebraicGeometry.Space.IsFinite.isIntegralHom`: finite morphisms are integral.
* `AlgebraicGeometry.Space.universallyClosed_of_isIntegralHom`,
  `AlgebraicGeometry.Space.universallyClosed_of_isFinite`: integral and finite morphisms are
  universally closed.
* `AlgebraicGeometry.Space.isIntegralHom_iff_isAffineHom_and_universallyClosed`: a morphism is
  integral if and only if it is affine and universally closed.

## References

* [Stacks Project, Tag 0414](https://stacks.math.columbia.edu/tag/0414)
* [Stacks Project, Tag 0415](https://stacks.math.columbia.edu/tag/0415)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 0414.** A finite morphism of algebraic spaces is integral. -/
@[stacks 0414 "first assertion: a finite morphism is integral"]
theorem IsFinite.isIntegralHom {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    (hf : IsFinite B S hS f) : IsIntegralHom B S hS f := by
  intro Z hZ g
  obtain ⟨W, p, q, hW, hp, hpb⟩ := hf Z hZ g
  exact ⟨W, p, q, hpb, hW, inferInstance⟩

/-- An integral morphism of algebraic spaces is universally closed. -/
theorem universallyClosed_of_isIntegralHom {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y}
    (hf : IsIntegralHom B S hS f) :
    UniversallyClosed B S hS f := by
  have hle : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsIntegralHom.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)) ≤
      MorphismProperty.inverseImage
        (topologically @IsClosedMap : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS) := by
    intro _ _ p hp
    have : _root_.AlgebraicGeometry.IsIntegralHom
      ((BigFppfOver.toScheme B S hS).map p) := hp
    exact ((BigFppfOver.toScheme B S hS).map p).isClosedMap
  exact universallyClosed_of_presheafIsClosedMap B S hS hX hY f
    (MorphismProperty.relative_monotone hle _
      (presheaf_of_holdsOnAffineBaseChange_of_isAlgebraicSpace B S hS
        isZariskiLocalAtTarget_isIntegralHom hX hY
        ((isIntegralHom_iff_holdsOnAffineBaseChange f).1 hf)))

/-- A finite morphism of algebraic spaces is universally closed. -/
theorem universallyClosed_of_isFinite {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y}
    (hf : IsFinite B S hS f) :
    UniversallyClosed B S hS f :=
  universallyClosed_of_isIntegralHom B S hS hX hY (IsFinite.isIntegralHom B S hS hf)

/-- **Stacks 0415.** A morphism of algebraic spaces is integral if and only if it is affine and
universally closed. -/
@[stacks 0415, ega "II 6.1.10"]
theorem isIntegralHom_iff_isAffineHom_and_universallyClosed
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) :
    IsIntegralHom B S hS f ↔
      IsAffineHom B S hS f ∧ UniversallyClosed B S hS f := by
  have hAffine :
      (yoneda.relativelyRepresentable f ∧
        (MorphismProperty.inverseImage
          (@_root_.AlgebraicGeometry.IsAffineHom.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf f) ↔ IsAffineHom B S hS f :=
    (isAffineHom_tfae_of_isAlgebraicSpace B S hS f hX hY).out 1 2
  rw [isIntegralHom_iff_representable B S hS f hX hY]
  constructor
  · rintro ⟨hrep, hf⟩
    have h := MorphismProperty.relative_monotone
      (fun _ _ p hp ↦ (_root_.AlgebraicGeometry.IsIntegralHom.iff_universallyClosed_and_isAffineHom
        (f := (BigFppfOver.toScheme B S hS).map p)).mp hp) _ hf
    exact ⟨hAffine.mp ⟨hrep, hrep, fun _ _ g a b hpb ↦ (h.property g a b hpb).2⟩,
      (presheaf_universallyClosed_iff B S hS hrep).mp
        ⟨hrep, fun _ _ g a b hpb ↦ (h.property g a b hpb).1⟩⟩
  · rintro ⟨ha, hc⟩
    obtain ⟨hrep, ha'⟩ := hAffine.mpr ha
    have hc' := (presheaf_universallyClosed_iff B S hS hrep).mpr hc
    exact ⟨hrep, hrep, fun _ _ g a b hpb ↦
      (_root_.AlgebraicGeometry.IsIntegralHom.iff_universallyClosed_and_isAffineHom
        (f := (BigFppfOver.toScheme B S hS).map b)).mpr
        ⟨hc'.property g a b hpb, ha'.property g a b hpb⟩⟩

end AlgebraicGeometry.Space

end
