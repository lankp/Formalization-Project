/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedImmersionFinitePresentation/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnFlatness.SubschemeFinitePresentation

/-!
# Closed immersions of finite presentation

A closed immersion is of finite presentation if and only if its sheaf of ideals is of finite type.
Finite type is stated by the ideals of the affine opens of the target.

## Main results

* `AlgebraicGeometry.locallyOfFinitePresentation_iff_fg_ker`,
  `AlgebraicGeometry.finitePresentation_iff_fg_ker`: a closed immersion is (locally) of finite
  presentation if and only if its kernel is finitely generated over every affine open of the target.

## References

* [Stacks Project, Tag 01TV](https://stacks.math.columbia.edu/tag/01TV)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- A closed immersion is locally of finite presentation exactly when its kernel ideal sheaf is
finitely generated over every affine open of the target. -/
theorem locallyOfFinitePresentation_iff_fg_ker (f : X ⟶ Y) [IsClosedImmersion f] :
    LocallyOfFinitePresentation f ↔ ∀ U : Y.affineOpens, (f.ker.ideal U).FG := by
  have h₁ : inv f.toImage ≫ f = f.ker.subschemeι :=
    (IsIso.inv_comp_eq _).mpr f.toImage_imageι.symm
  have h₂ : f.toImage ≫ f.ker.subschemeι = f := f.toImage_imageι
  rw [← DCAG.Flatness.locallyOfFinitePresentation_subschemeι_iff]
  refine ⟨fun hf ↦ h₁ ▸ HasRingHomProperty.comp_of_isOpenImmersion @LocallyOfFinitePresentation
      (Q := RingHom.FinitePresentation) (inv f.toImage) f hf,
    fun hf ↦ h₂ ▸ HasRingHomProperty.comp_of_isOpenImmersion
      @LocallyOfFinitePresentation (Q := RingHom.FinitePresentation) f.toImage
      f.ker.subschemeι hf⟩

/-- **Stacks 01TV.** A closed immersion is of finite presentation if and only if its sheaf of ideals
is of finite type, that is, its ideal over every affine open of the target is finitely generated. -/
@[stacks 01TV, ega "IV 1.4.5" "closed immersion case"]
theorem finitePresentation_iff_fg_ker (f : X ⟶ Y) [IsClosedImmersion f] :
    FinitePresentation f ↔ ∀ U : Y.affineOpens, (f.ker.ideal U).FG := by
  rw [show FinitePresentation f ↔ LocallyOfFinitePresentation f from
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, inferInstance, inferInstance⟩⟩,
    locallyOfFinitePresentation_iff_fg_ker]

end AlgebraicGeometry

end
