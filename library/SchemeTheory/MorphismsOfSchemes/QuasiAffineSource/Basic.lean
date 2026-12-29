/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiAffineSource/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Affine.QuasiAffine
public import SchemeTheory.MorphismsOfSchemes.Affine.QuasiAffineStability
import Preliminaries.Tags.EgaSgaAttribute

/-!
# A quasi-affine morphism into a quasi-affine scheme has quasi-affine source

Mathlib knows that an *affine* morphism into a quasi-affine scheme has quasi-affine source
(`AlgebraicGeometry.Scheme.IsQuasiAffine.of_isAffineHom`). This file proves the same statement for
a *quasi-affine* morphism.

## Main results

* `DCAG.QuasiAffineSource.isQuasiAffine_of_isQuasiAffineHom`: if `f : X ⟶ S` is quasi-affine and
  `S` is quasi-affine, then `X` is quasi-affine.

## References

* [Stacks Project, Tag 01SK](https://stacks.math.columbia.edu/tag/01SK)
* [Stacks Project, Tag 01P6](https://stacks.math.columbia.edu/tag/01P6)
* [Stacks Project, Tag 0892](https://stacks.math.columbia.edu/tag/0892)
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
