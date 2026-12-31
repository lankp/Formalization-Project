/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/AffineOpenRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.Divisors.RelativeProjGluing

/-!
# The restriction map between two affine opens

Let `U ≤ V` be affine opens of a scheme `S`. `Spec` of the restriction map `Γ(S, V) ⟶ Γ(S, U)` is an
open immersion, and the restriction map is flat.

## Main results

* `AlgebraicGeometry.Scheme.isOpenImmersion_Spec_map_presheaf_map`: `Spec` of the restriction map
  between two affine opens is an open immersion
* `AlgebraicGeometry.Scheme.flat_presheaf_map_of_isAffineOpen`: the restriction map between two
  affine opens is flat

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {U V : S.Opens}

/-- `Spec` of the restriction map between two affine opens is an open immersion. -/
theorem isOpenImmersion_Spec_map_presheaf_map (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : U ≤ V) : IsOpenImmersion (Spec.map (S.presheaf.map (homOfLE h).op)) := by
  have hcomp : IsOpenImmersion
      (Spec.map (S.presheaf.map (homOfLE h).op) ≫ hV.isoSpec.inv) := by
    rw [← DCAG.RelativeProj.isoSpec_inv_homOfLE hU hV h]
    infer_instance
  rwa [MorphismProperty.cancel_right_of_respectsIso (P := @IsOpenImmersion)] at hcomp

/-- The restriction map between two affine opens is flat. -/
theorem flat_presheaf_map_of_isAffineOpen (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : U ≤ V) : (S.presheaf.map (homOfLE h).op).hom.Flat := by
  have := isOpenImmersion_Spec_map_presheaf_map hU hV h
  exact HasRingHomProperty.Spec_iff (P := @Flat).mp inferInstance

end AlgebraicGeometry.Scheme

end
