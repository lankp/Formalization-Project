/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/LocalOnTarget/Unramified.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.FiniteLocallyFree.FpqcDescent
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties

/-!
# Unramified morphisms are fpqc local on the base

## Main results

* `AlgebraicGeometry.formallyUnramified_isLocalAtTarget_fpqc`: being formally unramified is fpqc
  local on the base.
* `AlgebraicGeometry.unramified_isLocalAtTarget_fpqc`: being unramified is fpqc local on the base.
* `AlgebraicGeometry.gUnramified_isLocalAtTarget_fpqc`: being G-unramified is fpqc local on the
  base.

## References

* [Stacks Project, Tag 02VM](https://stacks.math.columbia.edu/tag/02VM)
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- Being formally unramified is fpqc local on the base. -/
instance formallyUnramified_isLocalAtTarget_fpqc :
    MorphismProperty.IsLocalAtTarget
      (@FormallyUnramified : MorphismProperty Scheme.{u}) Scheme.fpqcPrecoverage :=
  have : IsZariskiLocalAtTarget (@FormallyUnramified : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @FormallyUnramified)
  have := DCAG.Descent.isStableUnderFlatBaseChange_of_isStableUnderBaseChange
    (@FormallyUnramified : MorphismProperty Scheme.{u})
  DCAG.Descent.isLocalAtTarget_fpqcPrecoverage _

/-- Being unramified is fpqc local on the base. See also [EGA, IV 17.7.3]. -/
@[stacks 02VM "unramified"]
instance unramified_isLocalAtTarget_fpqc :
    MorphismProperty.IsLocalAtTarget (@Unramified : MorphismProperty Scheme.{u})
      Scheme.fpqcPrecoverage := by
  rw [MorphismProperty.ext _ (@LocallyOfFiniteType ⊓ @FormallyUnramified)
    fun _ _ f ↦ unramified_iff_locallyOfFiniteType_and_formallyUnramified f]
  exact .inf _ _

/-- Being G-unramified is fpqc local on the base. See also [EGA, IV 17.7.3], [SGA, 4 IV 8.5.5]. -/
@[stacks 02VM "g_unramified", sga "3 VIB 2.1.2" "Remark 2.1.2"]
instance gUnramified_isLocalAtTarget_fpqc :
    MorphismProperty.IsLocalAtTarget (@GUnramified : MorphismProperty Scheme.{u})
      Scheme.fpqcPrecoverage := by
  rw [MorphismProperty.ext _ (@LocallyOfFinitePresentation ⊓ @FormallyUnramified)
    fun _ _ f ↦ gUnramified_iff_locallyOfFinitePresentation_and_formallyUnramified f]
  exact .inf _ _

end AlgebraicGeometry
