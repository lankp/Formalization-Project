/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/DegreeZeroGrading.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.DegreeZeroCore
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.FiniteVariable

/-!
# Commutative algebras in degree zero as graded algebras with divided powers

## Main definitions

* `DividedPowers.TateResolution.degreeZeroDPAlgebra`: a commutative algebra in degree zero.
* `DividedPowers.TateResolution.degreeZeroDPHom`: the homomorphism from it given by an algebra
  homomorphism into degree zero.

## References

* [Stacks Project, Tag 09PG](https://stacks.math.columbia.edu/tag/09PG)
* [Stacks Project, Tag 09PS](https://stacks.math.columbia.edu/tag/09PS)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w

attribute [local instance] GradedDPAlgebra.ring GradedDPAlgebra.algebra
  GradedDPAlgebra.graded GradedDPAlgebra.strict

section Grading

variable (R : Type u) (P : Type v) [CommRing R] [CommRing P] [Algebra R P]

/-- A commutative algebra in degree zero as a graded algebra with divided powers. -/
noncomputable def degreeZeroDPAlgebra : GradedDPAlgebra.{u, v} R where
  carrier := P
  ring := inferInstance
  algebra := inferInstance
  grade := degreeZeroGrade R P
  graded := inferInstance
  strict := inferInstance
  gamma := degreeZeroDividedPowers R P

/-- An element of positive degree is zero. -/
theorem eq_zero_of_mem_degreeZeroDPAlgebra_grade {n : ℕ} (hn : n ≠ 0)
    {x : (degreeZeroDPAlgebra R P).carrier}
    (hx : x ∈ (degreeZeroDPAlgebra R P).grade n) : x = 0 :=
  eq_zero_of_mem_degreeZeroGrade R P hn hx

/-- An element of the positive even part is zero. -/
theorem eq_zero_of_mem_positiveEvenPart_degreeZeroDPAlgebra
    {x : (degreeZeroDPAlgebra R P).carrier}
    (hx : x ∈ positiveEvenPart (degreeZeroDPAlgebra R P).grade) : x = 0 :=
  eq_zero_of_mem_positiveEvenPart_degreeZeroGrade R P hx

/-- An algebra homomorphism into the degree zero part of $D$ is a homomorphism of graded algebras
with divided powers. -/
noncomputable def degreeZeroDPHom (D : GradedDPAlgebra.{u, w} R)
    (f : (degreeZeroDPAlgebra R P).carrier →ₐ[R] D.carrier)
    (hf : ∀ p : (degreeZeroDPAlgebra R P).carrier, f p ∈ D.grade 0) :
    GradedDPHom (degreeZeroDPAlgebra R P) D where
  hom := f
  map_grade m a ha := by
    rcases m with _ | m
    · exact hf a
    · rw [eq_zero_of_mem_degreeZeroDPAlgebra_grade R P m.succ_ne_zero ha, map_zero]
      exact Submodule.zero_mem _
  map_dpow n a ha := by
    rw [eq_zero_of_mem_positiveEvenPart_degreeZeroDPAlgebra R P ha, map_zero]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [D.gamma.dpow_zero (Submodule.zero_mem _), DividedPowerStructure.dpow_zero _
        (Submodule.zero_mem _), map_one]
    · rw [dpow_zero_eq_zero _ hn, dpow_zero_eq_zero _ hn, map_zero]

/-- The underlying algebra homomorphism is the given one. -/
@[simp]
theorem degreeZeroDPHom_hom (D : GradedDPAlgebra.{u, w} R)
    (f : (degreeZeroDPAlgebra R P).carrier →ₐ[R] D.carrier)
    (hf : ∀ p : (degreeZeroDPAlgebra R P).carrier, f p ∈ D.grade 0) :
    (degreeZeroDPHom R P D f hf).hom = f := rfl

end Grading

end DividedPowers.TateResolution
