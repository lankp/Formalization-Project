/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/ProperFpqcLocalAtTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.FpqcLocalAtTarget

/-!
# Proper morphisms are fpqc local on the base

## Main results

* `AlgebraicGeometry.universallyClosed_isLocalAtTarget_fpqc`: being universally closed is fpqc local
  on the base.
* `AlgebraicGeometry.isSeparated_isLocalAtTarget_fpqc`: being separated is fpqc local on the base.
* `AlgebraicGeometry.isProper_isLocalAtTarget_fpqc`: being proper is fpqc local on the base.

## References

* [Stacks Project, Tag 02KS](https://stacks.math.columbia.edu/tag/02KS)
* [Stacks Project, Tag 02KU](https://stacks.math.columbia.edu/tag/02KU)
* [Stacks Project, Tag 02L1](https://stacks.math.columbia.edu/tag/02L1)
-/

@[expose] public section

open CategoryTheory MorphismProperty

universe u

namespace AlgebraicGeometry

/-- A morphism whose base change along a surjective flat quasi-compact morphism is separated is
separated. See also [SGA, 1 VIII 4.8], [SGA, 4 IV 8.5.5]. -/
@[ega "IV 2.7.1" "(i)"]
theorem isSeparated_descendsAlong_surjective_inf_flat_inf_quasiCompact :
    MorphismProperty.DescendsAlong (@IsSeparated : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  have := DCAG.Descent.isStableUnderBaseChange_surjective_inf_flat_inf_quasiCompact.{u}
  rw [IsSeparated.isSeparated_eq_diagonal_isClosedImmersion]
  exact instDescendsAlongDiagonalOfRespectsIsoOfIsStableUnderBaseChange
    @IsClosedImmersion (@Surjective ⊓ @Flat ⊓ @QuasiCompact)

/-- A morphism whose base change along a surjective flat quasi-compact morphism is proper is proper.
See also [SGA, 1 VIII 4.8]. -/
@[ega "IV 2.7.1" "(vii)", sga "4 IV 8.5.5" "Target"]
theorem isProper_descendsAlong_surjective_inf_flat_inf_quasiCompact :
    MorphismProperty.DescendsAlong (@IsProper : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  have := isSeparated_descendsAlong_surjective_inf_flat_inf_quasiCompact.{u}
  have : MorphismProperty.DescendsAlong
      (@IsSeparated ⊓ @UniversallyClosed : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := DescendsAlong.inf
  have h : MorphismProperty.DescendsAlong
      ((@IsSeparated ⊓ @UniversallyClosed : MorphismProperty Scheme.{u}) ⊓ @LocallyOfFiniteType)
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := DescendsAlong.inf
  rw [isProper_eq]
  exact h

/-- Being universally closed is fpqc local on the base. See also [EGA, IV 2.6.4]. -/
@[stacks 02KS]
instance universallyClosed_isLocalAtTarget_fpqc :
    MorphismProperty.IsLocalAtTarget (@UniversallyClosed : MorphismProperty Scheme.{u})
      Scheme.fpqcPrecoverage :=
  have := DCAG.Descent.isStableUnderFlatBaseChange_of_isStableUnderBaseChange
    (@UniversallyClosed : MorphismProperty Scheme.{u})
  DCAG.Descent.isLocalAtTarget_fpqcPrecoverage _

/-- Being separated is fpqc local on the base. See also [EGA, IV 2.7.1], [SGA, 1 VIII 4.8]. -/
@[stacks 02KU, sga "4 IV 8.5.5"]
instance isSeparated_isLocalAtTarget_fpqc :
    MorphismProperty.IsLocalAtTarget (@IsSeparated : MorphismProperty Scheme.{u})
      Scheme.fpqcPrecoverage :=
  have := isSeparated_descendsAlong_surjective_inf_flat_inf_quasiCompact.{u}
  have := DCAG.Descent.isStableUnderFlatBaseChange_of_isStableUnderBaseChange
    (@IsSeparated : MorphismProperty Scheme.{u})
  DCAG.Descent.isLocalAtTarget_fpqcPrecoverage _

/-- Being proper is fpqc local on the base. See also [EGA, IV 2.7.1], [SGA, 1 VIII 4.8]. -/
@[stacks 02L1, sga "4 IV 8.5.5"]
instance isProper_isLocalAtTarget_fpqc :
    MorphismProperty.IsLocalAtTarget (@IsProper : MorphismProperty Scheme.{u})
      Scheme.fpqcPrecoverage :=
  have := isProper_descendsAlong_surjective_inf_flat_inf_quasiCompact.{u}
  have := DCAG.Descent.isStableUnderFlatBaseChange_of_isStableUnderBaseChange
    (@IsProper : MorphismProperty Scheme.{u})
  DCAG.Descent.isLocalAtTarget_fpqcPrecoverage _

end AlgebraicGeometry
