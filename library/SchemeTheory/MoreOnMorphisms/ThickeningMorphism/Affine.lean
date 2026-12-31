/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/ThickeningMorphism/Affine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.Pushout.Affine
public import SchemeTheory.MoreOnMorphisms.Pushout.SchemePushout
public import SchemeTheory.MoreOnMorphisms.Pushout.ThickeningPushout
public import SchemeTheory.MoreOnMorphisms.ThickeningMorphism.Filtration
public import SchemeTheory.MoreOnMorphisms.Thickenings.Affine
public import SchemeTheory.MorphismsOfSchemes.Affine.QuasiAffine
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral

/-!
# Affine opens of a thickening

## Main results

* `DCAG.Thickenings.isAffineOpen_iff_isAffineOpen_preimage`: an open of the ambient scheme of a
  thickening is affine if and only if its inverse image is.

## References

* [Stacks Project, Tag 09ZV](https://stacks.math.columbia.edu/tag/09ZV)
* [Stacks Project, Tag 06AD](https://stacks.math.columbia.edu/tag/06AD)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace DCAG.Thickenings

universe u

/-- An open of the ambient scheme of a thickening is affine if and only if its inverse image is.
See also [Stacks, Tag 06AD]. -/
theorem isAffineOpen_iff_isAffineOpen_preimage {X X' : Scheme.{u}} {i : X ⟶ X'}
    (hi : IsThickening i) (U : X'.Opens) :
    IsAffineOpen U ↔ IsAffineOpen (i ⁻¹ᵁ U) := by
  have : IsClosedImmersion i := hi.1
  refine ⟨fun hU ↦ hU.preimage i, fun hU ↦ ?_⟩
  have : IsAffine (i ⁻¹ᵁ U).toScheme := hU
  exact isAffine_of_isThickening (hi.morphismRestrict U)

end DCAG.Thickenings
