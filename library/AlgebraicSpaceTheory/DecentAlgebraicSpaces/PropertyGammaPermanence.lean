/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/PropertyGammaPermanence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RepresentablePermanence
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.ConnectedNeighborhoods
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties

/-!
# Decency along representable morphisms

## Main results

* `AlgebraicGeometry.Space.isDecentSpace_yoneda`: a scheme is a decent algebraic space
* `AlgebraicGeometry.Space.isDecentSpace_of_relativelyRepresentable`: an algebraic space with a
  representable morphism to a decent one is decent

## References

* [Stacks Project, Tag 03KF](https://stacks.math.columbia.edu/tag/03KF)
* [Stacks Project, Tag 0ABT](https://stacks.math.columbia.edu/tag/0ABT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism from the spectrum of a field to a presheaf represented by a scheme over `S` is
quasi-compact. -/
theorem isQuasiCompact_fieldMorphism_yoneda (U : BigFppfOver B S hS)
    (p : FieldValuedPoint B S hS (yoneda.obj U)) :
    IsQuasiCompact B S hS (fieldMorphism B S hS (yoneda.obj U) p) := by
  rw [fieldMorphism_yoneda]
  refine quasiCompact_schemeMap_isQuasiCompact B S hS p.siteHom ?_
  have := finite_toScheme_siteObject B S hS (yoneda.obj U) p
  rw [quasiCompact_iff_forall_isAffineOpen]
  exact fun V _ ↦ (Set.toFinite _).isCompact

/-- The presheaf represented by a scheme over `S` is a decent algebraic space. -/
theorem isDecentSpace_yoneda (U : BigFppfOver B S hS) :
    IsDecentSpace B S hS (yoneda.obj U) := fun x =>
  let ⟨p, hp, hmono⟩ := hasMonomorphicFieldRepresentative_yoneda B S hS U x
  ⟨p, hp, hmono, isQuasiCompact_fieldMorphism_yoneda B S hS U p⟩

/-- Let `X ⟶ Y` be a representable morphism of presheaves with `X` an algebraic space. If `Y` is
decent, then so is `X` ([Stacks, Tag 0ABT], [Stacks, Tag 03KF]). -/
@[stacks 03KF "property_gamma, as condition (4) of Stacks 03JV"]
theorem isDecentSpace_of_relativelyRepresentable
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X) (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f) (hY : IsDecentSpace B S hS Y) :
    IsDecentSpace B S hS X := by
  intro x
  obtain ⟨r, hry, hrmono, hrqc⟩ := hY (pointsMap B S hS X f x)
  obtain ⟨z, hz⟩ := (range_pointsMap_of_isPullback B S hS
    (hf.isPullback (fieldMorphism B S hS Y r))).ge (show x ∈ setFibre B S hS f r from hry.symm)
  have hqmono : Mono (hf.fst (fieldMorphism B S hS Y r)) :=
    (hf.isPullback (fieldMorphism B S hS Y r)).mono_fst_of_mono hrmono
  have hqqc : IsQuasiCompact B S hS (hf.fst (fieldMorphism B S hS Y r)) :=
    isQuasiCompact_of_isPullback B S hS (hf.isPullback (fieldMorphism B S hS Y r)).flip hrqc
  obtain ⟨r', hr'z, hr'mono⟩ :=
    hasMonomorphicFieldRepresentative_yoneda B S hS (hf.pullback (fieldMorphism B S hS Y r)) z
  refine ⟨FieldValuedPoint.map B S hS _ (hf.fst (fieldMorphism B S hS Y r)) r', ?_, ?_, ?_⟩
  · rwa [← pointsMap_class, hr'z]
  · rw [fieldMorphism_map]
    exact mono_comp' hr'mono hqmono
  · rw [fieldMorphism_map]
    exact isQuasiCompact_comp B S hS
      (isAlgebraicSpace_yoneda B S hS (hf.pullback (fieldMorphism B S hS Y r))) hX _ _
      (isQuasiCompact_fieldMorphism_yoneda B S hS _ r') hqqc

end AlgebraicGeometry.Space

add_to_stacks 0ABT "decent"
  AlgebraicGeometry.Space.isDecentSpace_of_relativelyRepresentable

end
