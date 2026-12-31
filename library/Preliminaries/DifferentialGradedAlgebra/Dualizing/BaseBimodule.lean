/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseBimodule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DifferentialGradedResolution
public import Preliminaries.DifferentialGradedAlgebra.Module.DegreeZeroAlgebra

/-!
# Bimodules over the base ring

Let `R` be a commutative ring and `(B, d)` a differential graded `R`-algebra. A right differential
graded `B`-module is a differential graded `(R, B)`-bimodule in exactly one way, where `R` is in
degree zero: the left action is scalar multiplication.

## Main definitions

* `Dualizing.baseLeftAction`: the left action of `R` on a complex of `R`-modules

## Main results

* `Dualizing.baseLeftAction_unique`: it is the only left action

## References

* [Stacks Project, Tag 0FQI](https://stacks.math.columbia.edu/tag/0FQI)
* [Stacks Project, Tag 0FQ3](https://stacks.math.columbia.edu/tag/0FQ3)
-/

@[expose] public noncomputable section

open CategoryTheory CochainComplex CochainComplex.HomComplex DifferentialGraded
  DifferentialGradedModule

universe u

namespace Dualizing

variable {R : Type u} [CommRing R]

/-- The identity cochain of degree zero sends a homogeneous element to itself. -/
private theorem ofHom_id_v_coe (B : DifferentialGradedAlgebra.{u, u} R)
    (M : DifferentialGradedModule B) (p q : ℤ) (h : p + 0 = q) (x : M.grading p) :
    ((show M.grading q from ((Cochain.ofHom (𝟙 M.toCochainComplex)).v p q h) x) : M.M) =
      (x : M.M) := by
  obtain rfl : p = q := by lia
  rfl

/-- The left action of `R` in degree zero on a complex of `R`-modules by scalar multiplication. -/
def baseLeftAction (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    (baseAlgebra R).LeftAction M :=
  (DifferentialGradedAlgebra.leftActionEquivHom (baseAlgebra R) M).1.symm
    (baseHom (endomorphismDGA M).algebra)

/-- In degree zero the scalar action is the scalar multiple of the identity cochain. -/
theorem baseLeftAction_action_zero (M : CochainComplex (ModuleCat.{u} R) ℤ)
    (a : (baseAlgebra R).grading 0) :
    (baseLeftAction M).action 0 a = (a : R) • Cochain.ofHom (𝟙 M) := by
  have hhom : (DifferentialGradedAlgebra.leftActionEquivHom (baseAlgebra R) M).1
      (baseLeftAction M) = baseHom (endomorphismDGA M).algebra :=
    (DifferentialGradedAlgebra.leftActionEquivHom (baseAlgebra R) M).1.apply_symm_apply _
  rw [← (DifferentialGradedAlgebra.leftActionEquivHom (baseAlgebra R) M).2
    (baseLeftAction M) 0 a]
  generalize_proofs p1 p2 p3 p4
  have hv : ((DifferentialGradedAlgebra.leftActionEquivHom (baseAlgebra R) M).1
      (baseLeftAction M)).toAlgebraHom (a : R) =
      (a : R) • (1 : (endomorphismDGA M).algebra.A) := by
    rw [congrArg (fun ψ ↦ DifferentialGradedAlgebra.Hom.toAlgebraHom ψ (a : R)) hhom]
    change (algebraMap R (endomorphismDGA M).algebra.A) (a : R) = _
    rw [Algebra.algebraMap_eq_smul_one]
  rw [show (⟨_, p3⟩ : (endomorphismDGA M).algebra.grading 0) =
      (a : R) • ⟨1, SetLike.one_mem_graded (endomorphismDGA M).algebra.grading⟩ from
    Subtype.ext hv, map_smul, (endomorphismDGA M).map_one]

/-- A homogeneous element of nonzero degree of `Dualizing.baseAlgebra R` is zero. -/
private theorem baseAlgebra_grading_eq_zero {n : ℤ} (hn : n ≠ 0) (a : (baseAlgebra R).grading n) :
    a = 0 := by
  ext; simpa [DifferentialGradedAlgebra.degreeZeroGrading, hn] using a.property

/-- Outside degree zero the scalar action vanishes, the grading of `Dualizing.baseAlgebra R`
being trivial there. -/
theorem baseLeftAction_action_of_ne (M : CochainComplex (ModuleCat.{u} R) ℤ) {n : ℤ} (hn : n ≠ 0)
    (a : (baseAlgebra R).grading n) : (baseLeftAction M).action n a = 0 := by
  rw [baseAlgebra_grading_eq_zero hn a, map_zero]

/-- The left action of `a ∈ R` on a homogeneous element is multiplication by `a`. -/
theorem baseLeftAction_v_coe (B : DifferentialGradedAlgebra.{u, u} R)
    (M : DifferentialGradedModule B) {n : ℤ} (a : (baseAlgebra R).grading n)
    (p q : ℤ) (h : p + n = q) (x : M.grading p) :
    ((show M.grading q from
        ((baseLeftAction M.toCochainComplex).action n a).v p q h x) : M.M) =
      (a : R) • (x : M.M) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [baseLeftAction_action_zero, Cochain.smul_v]
    change (a : R) • ((show M.grading q from
      ((Cochain.ofHom (𝟙 M.toCochainComplex)).v p q h) x : M.M)) = _
    rw [ofHom_id_v_coe]
  · rw [baseLeftAction_action_of_ne _ hn, Cochain.zero_v, baseAlgebra_grading_eq_zero hn a]
    change (0 : M.M) = _
    rw [ZeroMemClass.coe_zero, zero_smul]

/-- Scalar multiplication is the only left action of `R` in degree zero. -/
theorem baseLeftAction_unique (M : CochainComplex (ModuleCat.{u} R) ℤ)
    (L : (baseAlgebra R).LeftAction M) : L = baseLeftAction M := by
  refine DifferentialGradedAlgebra.LeftAction.ext_action fun n a ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · have ha : ((a : R) • ⟨1, SetLike.one_mem_graded (baseAlgebra R).grading⟩ :
        (baseAlgebra R).grading 0) = a := by
      refine Subtype.ext ?_
      change (a : R) • (1 : R) = (a : R)
      rw [smul_eq_mul, mul_one]
    calc (L.action 0) a = (L.action 0) ((a : R) • ⟨1, _⟩) := by rw [ha]
      _ = (a : R) • (L.action 0) ⟨1, _⟩ := map_smul _ _ _
      _ = (a : R) • Cochain.ofHom (𝟙 M) := by rw [L.map_one]
      _ = (baseLeftAction M).action 0 a := (baseLeftAction_action_zero M a).symm
  · rw [baseLeftAction_action_of_ne _ hn, baseAlgebra_grading_eq_zero hn a, map_zero]

end Dualizing

end
