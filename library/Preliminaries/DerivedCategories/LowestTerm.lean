/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/StrictlyPerfectHomQuasiIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the statements on the lowest term
of a complex; the exact sequence.
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexHomotopy
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso

/-!
# The lowest term of a complex

Let `E` be a complex in an abelian category with `E^{a-1} = 0`. There is a projection `E ⟶ E^a[-a]`.
It is an isomorphism in the degree `a`, and its kernel has the terms `E^i` for `i ≠ a`.

## Main definitions

* `CochainComplex.bottomProjection`: the projection.

## Main results

* `CochainComplex.shortExact_bottomProjection`: the short exact sequence of the projection.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex

variable {A : Type*} [Category* A] [Abelian A]

/-- The projection of a complex `E` with `E^{a-1} = 0` onto its term `E^a`, placed in the degree
`a`. -/
noncomputable def bottomProjection (E : CochainComplex A ℤ) (a : ℤ) (ha : IsZero (E.X (a - 1))) :
    E ⟶ (HomologicalComplex.single A (ComplexShape.up ℤ) a).obj (E.X a) :=
  HomologicalComplex.mkHomToSingle (𝟙 (E.X a)) (fun i hi ↦ by
    obtain rfl : i = a - 1 := by
      change i + 1 = a at hi
      lia
    simpa using ha.eq_of_src (E.d (a - 1) a) 0)

/-- In the degree `a` the projection is the canonical isomorphism. -/
lemma bottomProjection_f_self (E : CochainComplex A ℤ) (a : ℤ) (ha : IsZero (E.X (a - 1))) :
    (bottomProjection E a ha).f a =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) a (E.X a)).inv := by
  simp [bottomProjection, HomologicalComplex.mkHomToSingle_f]

/-- In the degree `a` the projection is an isomorphism. -/
lemma isIso_bottomProjection_f_self (E : CochainComplex A ℤ) (a : ℤ)
    (ha : IsZero (E.X (a - 1))) : IsIso ((bottomProjection E a ha).f a) := by
  rw [bottomProjection_f_self]
  infer_instance

/-- The kernel of the projection vanishes in the degree `a`. -/
lemma isZero_kernel_bottomProjection_X_self (E : CochainComplex A ℤ) (a : ℤ)
    (ha : IsZero (E.X (a - 1))) : IsZero ((kernel (bottomProjection E a ha)).X a) := by
  have := isIso_bottomProjection_f_self E a ha
  refine IsZero.of_mono_eq_zero ((kernel.ι (bottomProjection E a ha)).f a) ?_
  apply zero_of_comp_mono ((bottomProjection E a ha).f a)
  rw [← HomologicalComplex.comp_f, kernel.condition, HomologicalComplex.zero_f]

/-- In the degrees `i ≠ a` the inclusion of the kernel of the projection is an isomorphism. -/
lemma isIso_kernel_ι_bottomProjection_f (E : CochainComplex A ℤ) (a : ℤ)
    (ha : IsZero (E.X (a - 1))) (i : ℤ) (hi : i ≠ a) :
    IsIso ((kernel.ι (bottomProjection E a ha)).f i) :=
  DCAG.TotalComplexQuasiIso.isIso_of_isLimit_kernelFork_of_isZero _
    (isLimitForkMapOfIsLimit' (HomologicalComplex.eval A (ComplexShape.up ℤ) i)
      (kernel.condition (bottomProjection E a ha)) (kernelIsKernel _))
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) a (E.X a) i hi)

/-- The projection onto the lowest term and its kernel form a short exact sequence. -/
lemma shortExact_bottomProjection (E : CochainComplex A ℤ) (a : ℤ) (ha : IsZero (E.X (a - 1))) :
    (ShortComplex.mk _ _ (kernel.condition (bottomProjection E a ha))).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
  epi_g := HomologicalComplex.epi_of_epi_f _ fun i ↦ by
    obtain rfl | hi := eq_or_ne i a
    · exact @IsIso.epi_of_iso _ _ _ _ _ (isIso_bottomProjection_f_self E i ha)
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) a (E.X a) i hi).epi _

end CochainComplex

end
