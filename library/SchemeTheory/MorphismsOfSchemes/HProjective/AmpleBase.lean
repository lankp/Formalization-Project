/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HProjective/AmpleBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.NormInvertible.Recognition
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.HProjective
public import SchemeTheory.MorphismsOfSchemes.AmplePullback.TensorLargePowers
public import SchemeTheory.MorphismsOfSchemes.HProjective.QuasiProjectiveOfHQuasiProjective
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Ample modules on affine schemes

## Main results

* `DCAG.HProjective.exists_isAmple_of_isAffine`: an affine scheme has an ample invertible module.

## References

* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
-/

@[expose] public noncomputable section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace DCAG.HProjective

/-- An affine scheme has an ample invertible module. -/
theorem exists_isAmple_of_isAffine (S : Scheme.{u}) [IsAffine S] :
    ∃ (M : S.Modules) (h : DCAG.Ample.IsInvertibleModule S M),
      letI := h; DCAG.Ample.IsAmple S M :=
  ⟨DCAG.Ample.unitModule S, DCAG.Ample.isInvertibleModule_unit S,
    DCAG.Ample.isAmple_unitModule_of_isAffine S⟩

end DCAG.HProjective
