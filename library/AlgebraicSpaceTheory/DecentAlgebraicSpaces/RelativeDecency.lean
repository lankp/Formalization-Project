/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/RelativeDecency.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties

/-!
# The source of a decent morphism

If a morphism of algebraic spaces and its target are decent, then its source is decent.

## Main results

* `AlgebraicGeometry.Space.isDecentSpace_of_isDecent`: the source of a decent morphism to a decent
  algebraic space is decent

## References

* [Stacks Project, Tag 0ABY](https://stacks.math.columbia.edu/tag/0ABY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- If a morphism of algebraic spaces is decent and its target is decent, then its source is decent.
-/
@[stacks 0ABY "decent"]
theorem isDecentSpace_of_isDecent (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (hYdecent : IsDecentSpace B S hS Y) (hfdecent : IsDecent B S hS f) :
    IsDecentSpace B S hS X := by
  intro x
  obtain ⟨r, hr, hrmono, hrqc⟩ := hYdecent (pointsMap B S hS X f x)
  have sq := IsPullback.of_hasPullback (fieldMorphism B S hS Y r) f
  obtain ⟨w, -, rfl⟩ := exists_points_of_isPullback B S hS sq
    ((r.tautological B S hS).class B S hS _) x
    ((FieldValuedPoint.pointsMap_class_tautological B S hS r).trans hr)
  obtain ⟨s, rfl, hsmono, hsqc⟩ := hfdecent r.siteObject (fieldMorphism B S hS Y r) w
  refine ⟨FieldValuedPoint.map B S hS _ (pullback.snd _ f) s, (pointsMap_class B S hS _ _ s).symm,
    ?_, ?_⟩
  · rw [fieldMorphism_map]
    exact mono_comp' hsmono pullback.snd_of_mono
  · rw [fieldMorphism_map]
    exact isQuasiCompact_comp B S hS
      (isAlgebraicSpace_pullback B S hS _ f (isAlgebraicSpace_yoneda B S hS _) hX hY) hX
      _ _ hsqc (isQuasiCompact_of_isPullback B S hS sq hrqc)

end AlgebraicGeometry.Space

end
