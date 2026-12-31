/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/SmoothFpqcLocalAtTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.FpqcLocalAtTarget

/-!
# Smoothness is fpqc local on the base

## Main results

* `DCAG.Descent.smooth_isLocalAtTarget_fpqc`: smoothness of a morphism of schemes is fpqc local on
  the base.

## References

* [Stacks Project, Tag 02VL](https://stacks.math.columbia.edu/tag/02VL)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Descent

/-- Smoothness of a morphism of schemes is fpqc local on the base. See also [SGA, 3 VIB 2.1.2]. -/
@[stacks 02VL, sga "3 VIIA 8.3.1" "Final descent step"]
instance smooth_isLocalAtTarget_fpqc :
    MorphismProperty.IsLocalAtTarget (@Smooth : MorphismProperty Scheme.{u})
      Scheme.fpqcPrecoverage :=
  have : IsZariskiLocalAtTarget (@Smooth : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Smooth)
  have := isStableUnderFlatBaseChange_of_isStableUnderBaseChange
    (@Smooth : MorphismProperty Scheme.{u})
  isLocalAtTarget_fpqcPrecoverage _

end DCAG.Descent
