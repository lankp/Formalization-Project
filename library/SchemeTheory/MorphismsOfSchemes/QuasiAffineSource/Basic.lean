/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiAffineSource/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Affine.QuasiAffine
public import SchemeTheory.MorphismsOfSchemes.Affine.QuasiAffineStability
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Affine morphisms are quasi-affine

* `DCAG.QuasiAffineSource.isQuasiAffineHom_of_isAffineHom`: an affine morphism is quasi-affine.

## References

* [Stacks Project, Tag 01SK](https://stacks.math.columbia.edu/tag/01SK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace DCAG.QuasiAffineSource

open AlgebraicGeometry

/-! ### Affine morphisms are quasi-affine -/

/-- An affine morphism is quasi-affine. -/
instance isQuasiAffineHom_of_isAffineHom {X S : Scheme.{u}} (f : X ⟶ S) [IsAffineHom f] :
    IsQuasiAffineHom f := by
  constructor
  intro U hU
  have : IsAffine (f ⁻¹ᵁ U).toScheme := hU.preimage f
  infer_instance

end DCAG.QuasiAffineSource

end
