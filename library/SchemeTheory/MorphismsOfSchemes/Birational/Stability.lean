/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Birational/Stability.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Preliminaries.Topology.Irreducible.GenericPoints
public import SchemeTheory.ConstructionsOfSchemes.SigmaPoints
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.Normalization.GenericPoints
public import SchemeTheory.Varieties.NormalizationBaseChange.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Stability properties of birational morphisms

## Main results

* `AlgebraicGeometry.IsBirational.comp`: a composite of birational morphisms is birational.
* `AlgebraicGeometry.IsBirational.morphismRestrict`: the restriction of a birational morphism to an
  open of the target is birational.
* `AlgebraicGeometry.isBirational_of_isIso_morphismRestrict`: a morphism is birational if it is an
  isomorphism over an open that contains the generic points of the target and whose preimage
  contains those of the source.

## References

* [Stacks Project, Tag 01RO](https://stacks.math.columbia.edu/tag/01RO)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A point of an open `U` is a generic point of `U` if and only if it is a generic point of `X`. -/
private theorem mem_genericPoints_opens_iff {X : Scheme.{u}} (U : X.Opens) (x : U.toScheme) :
    x ∈ genericPoints U.toScheme ↔ x.1 ∈ genericPoints X := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · simpa only [Scheme.genericPointsInOpenEquiv_symm_val X U ⟨x, hx⟩] using
      ((Scheme.genericPointsInOpenEquiv X U).symm ⟨x, hx⟩).1.2
  · have h := (Scheme.genericPointsInOpenEquiv X U ⟨⟨x.1, hx⟩, x.2⟩).2
    rwa [show (Scheme.genericPointsInOpenEquiv X U ⟨⟨x.1, hx⟩, x.2⟩).1 = x from
      Subtype.ext (Scheme.genericPointsInOpenEquiv_val X U ⟨⟨x.1, hx⟩, x.2⟩)] at h

/-- The restriction of `f` to an open of the target is an isomorphism on a stalk if and only if `f`
is. -/
private theorem isIso_stalkMap_morphismRestrict_iff {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
    (x : f ⁻¹ᵁ U) : IsIso ((f ∣_ U).stalkMap x) ↔ IsIso (f.stalkMap x.1) :=
  MorphismProperty.arrow_mk_iso_iff (P := .isomorphisms _) (morphismRestrictStalkMap f U x)

/-- A composite of birational morphisms is birational. -/
theorem IsBirational.comp {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsBirational f) (hg : IsBirational g) : IsBirational (f ≫ g) := by
  refine isBirational_of_bijOn_of_isIso_stalkMap _ ?_ ?_
  · have h : (⇑(f ≫ g) : X → Z) = ⇑g ∘ ⇑f := funext fun x ↦ Scheme.Hom.comp_apply f g x
    rw [h]
    exact hg.bijOn.comp hf.bijOn
  · intro x hx
    rw [Scheme.Hom.stalkMap_comp]
    exact IsIso.comp_isIso' (hg.isIso_stalkMap _ (hf.bijOn.mapsTo hx)) (hf.isIso_stalkMap x hx)

/-- The restriction of a birational morphism to an open of the target is birational. -/
theorem IsBirational.morphismRestrict {X Y : Scheme.{u}} {f : X ⟶ Y}
    (hf : IsBirational f) (U : Y.Opens) : IsBirational (f ∣_ U) := by
  refine isBirational_of_bijOn_of_isIso_stalkMap _ ⟨?_, ?_, ?_⟩ ?_
  · intro x hx
    rw [mem_genericPoints_opens_iff] at hx ⊢
    rw [morphismRestrict_base_coe]
    exact hf.bijOn.mapsTo hx
  · intro x hx y hy hxy
    refine Subtype.ext (hf.bijOn.injOn ((mem_genericPoints_opens_iff _ _).1 hx)
      ((mem_genericPoints_opens_iff _ _).1 hy) ?_)
    rw [← morphismRestrict_base_coe f U x, ← morphismRestrict_base_coe f U y, hxy]
  · intro y hy
    obtain ⟨x, hx, hfx⟩ := hf.bijOn.surjOn ((mem_genericPoints_opens_iff _ _).1 hy)
    have hxU : x ∈ f ⁻¹ᵁ U := show f x ∈ U from hfx ▸ y.2
    exact ⟨⟨x, hxU⟩, (mem_genericPoints_opens_iff _ ⟨x, hxU⟩).2 hx,
      Subtype.ext ((morphismRestrict_base_coe f U _).trans hfx)⟩
  · intro x hx
    exact (isIso_stalkMap_morphismRestrict_iff f U x).2
      (hf.isIso_stalkMap x.1 ((mem_genericPoints_opens_iff _ _).1 hx))

/-- Let `f : X ⟶ Y` be an isomorphism over an open `U` of `Y`. If `U` contains the generic points of
`Y` and `f⁻¹U` contains those of `X`, then `f` is birational. -/
@[ega "I 6.5.5" "(ii), special case"]
theorem isBirational_of_isIso_morphismRestrict
    {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
    (hU : IsIso (f ∣_ U))
    (hX : ∀ x : X, x ∈ genericPoints X → f x ∈ U)
    (hY : ∀ y : Y, y ∈ genericPoints Y → y ∈ U) :
    IsBirational f := by
  let : IsIso (f ∣_ U) := hU
  have hmap (z : (f ⁻¹ᵁ U).toScheme) : ((f ∣_ U) z).1 = f z.1 := morphismRestrict_base_coe f U z
  have hmem : ∀ x : X, x ∈ genericPoints X → x ∈ f ⁻¹ᵁ U := hX
  refine isBirational_of_bijOn_of_isIso_stalkMap _ ⟨?_, ?_, ?_⟩ ?_
  · intro x hx
    have hz : (⟨x, hmem x hx⟩ : (f ⁻¹ᵁ U).toScheme) ∈ genericPoints (f ⁻¹ᵁ U).toScheme :=
      (mem_genericPoints_opens_iff _ _).2 hx
    have := (mem_genericPoints_opens_iff U
      ((f ∣_ U) (⟨x, hmem x hx⟩ : (f ⁻¹ᵁ U).toScheme))).1
      ((f ∣_ U).homeomorph.mem_genericPoints hz)
    rwa [hmap ⟨x, hmem x hx⟩] at this
  · intro x hx x' hx' hxx'
    have hz : (f ∣_ U) (⟨x, hmem x hx⟩ : (f ⁻¹ᵁ U).toScheme) =
        (f ∣_ U) (⟨x', hmem x' hx'⟩ : (f ⁻¹ᵁ U).toScheme) :=
      Subtype.ext ((hmap ⟨x, hmem x hx⟩).trans (hxx'.trans (hmap ⟨x', hmem x' hx'⟩).symm))
    exact congrArg Subtype.val ((f ∣_ U).homeomorph.injective hz)
  · intro y hy
    have hw : (⟨y, hY y hy⟩ : U.toScheme) ∈ genericPoints U.toScheme :=
      (mem_genericPoints_opens_iff _ _).2 hy
    refine ⟨((f ∣_ U).homeomorph.symm ⟨y, hY y hy⟩).1,
      (mem_genericPoints_opens_iff _ _).1
        ((f ∣_ U).homeomorph.symm.mem_genericPoints hw), ?_⟩
    rw [← hmap]
    exact congrArg Subtype.val ((f ∣_ U).homeomorph.apply_symm_apply ⟨y, hY y hy⟩)
  · intro x hx
    exact (isIso_stalkMap_morphismRestrict_iff f U ⟨x, hmem x hx⟩).1
      (((isIso_iff_isIso_stalkMap (f ∣_ U)).mp hU).2 _)

end AlgebraicGeometry
