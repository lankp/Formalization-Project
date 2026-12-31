/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/FpqcOpenImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.FpqcLocalAtTarget

/-!
# Open immersions are fpqc local on the base

## Main results

* `DCAG.Descent.isOpenImmersion_isLocalAtTarget_fpqc`: being an open immersion is fpqc local on the
  base.

## References

* [Stacks Project, Tag 02L3](https://stacks.math.columbia.edu/tag/02L3)
-/

@[expose] public section

open CategoryTheory MorphismProperty AlgebraicGeometry

universe u

namespace DCAG.Descent

/-- Being an open immersion is fpqc local on the base. -/
@[stacks 02L3,
  ega "IV 2.7.1" "descent direction of (x)",
  sga "1 VIII 5.5" "open-immersion clause",
  sga "4 IV 8.5.5"]
instance isOpenImmersion_isLocalAtTarget_fpqc :
    MorphismProperty.IsLocalAtTarget (@IsOpenImmersion : MorphismProperty Scheme.{u})
      Scheme.fpqcPrecoverage :=
  isLocalAtTarget_fpqcPrecoverage _

end DCAG.Descent

end
