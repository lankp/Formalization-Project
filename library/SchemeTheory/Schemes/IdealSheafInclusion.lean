/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedImmersion/IdealSheafInclusion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# The defining ideal sheaf of an inclusion of closed subschemes

Let `X` be a scheme and let `I ≤ J` be two `AlgebraicGeometry.Scheme.IdealSheafData` on `X`. The
closed subscheme cut out by `J` is a closed subscheme of the one cut out by `I`, by
`AlgebraicGeometry.Scheme.IdealSheafData.inclusion`, and this file computes the defining ideal
sheaf of that inclusion: on the chart `I.subschemeι ⁻¹ᵁ U` over an affine open `U ⊆ X` it is the
image of `J.ideal U` in `Γ(X, U) ⧸ I.ideal U`, i.e. `J(U)/I(U)`.

## Main results

* `DCAG.ClosedImmersion.ker_inclusion_ideal` and `DCAG.ClosedImmersion.ker_app_inclusion` are
  the computation of the defining ideal sheaf of
  `AlgebraicGeometry.Scheme.IdealSheafData.inclusion`, as an ideal-sheaf datum and as the kernel
  of the map on sections.
* `DCAG.ClosedImmersion.map_ker_app_inclusion` reads the same computation through
  `AlgebraicGeometry.Scheme.IdealSheafData.subschemeObjIso`, where it becomes literally the image
  of `J.ideal U` under `Ideal.Quotient.mk (I.ideal U)`.
* `DCAG.ClosedImmersion.isClosedImmersion_inclusion`: the inclusion is a closed immersion.

## Implementation notes

In `DCAG.ClosedImmersion.ker_ideal_preimage` the affineness of the chart `g ⁻¹ᵁ U` is a
hypothesis; `AlgebraicGeometry.IsAffineOpen.preimage` supplies it for an affine morphism.

## References

* [Stacks Project, Tag 01QQ](https://stacks.math.columbia.edu/tag/01QQ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.ClosedImmersion

variable {X Y Z : Scheme.{u}}

/-! ### The inclusion of closed subschemes -/

variable {I J : X.IdealSheafData}

/-- The inclusion of the closed subscheme cut out by `J` into the one cut out by `I ≤ J` is a
closed immersion. -/
instance isClosedImmersion_inclusion (h : I ≤ J) :
    IsClosedImmersion (Scheme.IdealSheafData.inclusion h) := by
  have : IsClosedImmersion (Scheme.IdealSheafData.inclusion h ≫ I.subschemeι) := by
    rw [Scheme.IdealSheafData.inclusion_subschemeι]; infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion _ I.subschemeι

end DCAG.ClosedImmersion

end
