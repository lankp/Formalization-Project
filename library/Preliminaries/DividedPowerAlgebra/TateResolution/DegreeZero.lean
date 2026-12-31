/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/DegreeZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.DegreeZeroCore
public import Preliminaries.DividedPowerAlgebra.TateResolution.Homology.GradedAlgebra

/-!
# Commutative algebras in degree zero as differential graded algebras

The zero differential makes a commutative algebra in degree zero a differential graded algebra
with divided powers. It is the first algebra of a Tate resolution.

## Main results

* `DividedPowers.TateResolution.degreeZeroIsDifferentialGradedAlgebra`,
  `degreeZeroIsCompatibleWithDifferential`

## References

* [Stacks Project, Tag 09PJ](https://stacks.math.columbia.edu/tag/09PJ)
* [Stacks Project, Tag 09PN](https://stacks.math.columbia.edu/tag/09PN)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v

variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]

/-- The zero map makes an algebra in degree zero a differential graded algebra. -/
instance degreeZeroIsDifferentialGradedAlgebra :
    IsDifferentialGradedAlgebra (degreeZeroGrade R A) (0 : A →ₗ[R] A) where
  d_grade_zero _ := rfl
  d_mem _ := Submodule.zero_mem _
  d_sq_zero _ := rfl
  leibniz _ _ := by simp

/-- The zero differential is compatible with the divided powers. -/
instance degreeZeroIsCompatibleWithDifferential :
    IsCompatibleWithDifferential (degreeZeroDividedPowers R A) (0 : A →ₗ[R] A) where
  d_dpow _ _ := by simp

end DividedPowers.TateResolution
