/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjTwistGradedPieces.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Mathlib.Algebra.Module.GradedModule
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.GradedLocalizedModule
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist

/-!
# The twists over a standard open are the graded parts of one localization

Let `𝒜` be a graded ring and `f ∈ 𝒜 d` homogeneous. The sections of `𝒪(n)` over the standard open
`D₊(f)` are the part of degree `n` of the localization `S_f`.

## Main results

* `AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeZeroLocalization_twistGrading_eq`: The
  degree-zero localization at `f` of the ring shifted by `n` is the part of degree `n` of the
  localization `S_f`.

## References

* [Stacks Project, Tag 01M6](https://stacks.math.columbia.edu/tag/01M6)
* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
-/

@[expose] public section

universe u v w t

open DirectSum

/-- The grading action used for a naturally graded ring acting on an integer-graded module. -/
local instance : VAdd ℕ ℤ where
  vadd n z := (n : ℤ) + z

variable {S : Type u} {M : Type v} {σ : Type w} {τ : Type t}
  [CommRing S] [AddCommGroup M] [Module S M]
  [SetLike σ S] [AddSubgroupClass σ S] (𝒜 : ℕ → σ) [GradedRing 𝒜]
  [SetLike τ M] [AddSubgroupClass τ M] (𝒨 : ℤ → τ) [Decomposition 𝒨]
  [SetLike.GradedSMul 𝒜 𝒨]

/-- The degree-zero localization `M₍f₎` is contained in the degree-zero graded piece of
`M_f`. -/
theorem mem_gradedPiece_zero_of_mem_degreeZeroLocalization {f : S} {d : ℕ} (hf : f ∈ 𝒜 d)
    (y : LocalizedModule.Away (R := S) f M)
    (hy : y ∈ GradedModuleDegreeZeroLocalization 𝒜 𝒨 f) :
    y ∈ DCAG.GradedLocalization.gradedPiece 𝒜 𝒨 f 0 := by
  let _ := Module.compHom (R := Localization.Away f)
    (LocalizedModule.Away (R := S) f M)
    (algebraMap (HomogeneousLocalization.Away 𝒜 f) (Localization.Away f))
  induction hy using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨d', n, hf', x, hx, rfl⟩ := hy
      exact DCAG.GradedLocalization.mk_mem_gradedPiece 𝒜 𝒨 hf' (by simpa using hx)
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul a y _ hy => exact DCAG.GradedLocalization.smul_mem_gradedPiece 𝒜 𝒨 hf 0 a hy

/-- The degree-zero graded piece of `M_f` is contained in the degree-zero localization
`M₍f₎`. -/
theorem mem_degreeZeroLocalization_of_mem_gradedPiece_zero {f : S}
    (y : LocalizedModule.Away (R := S) f M)
    (hy : y ∈ DCAG.GradedLocalization.gradedPiece 𝒜 𝒨 f 0) :
    y ∈ GradedModuleDegreeZeroLocalization 𝒜 𝒨 f := by
  let _ := Module.compHom (R := Localization.Away f)
    (LocalizedModule.Away (R := S) f M)
    (algebraMap (HomogeneousLocalization.Away 𝒜 f) (Localization.Away f))
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
      obtain ⟨d', n, hf', x, hx, rfl⟩ := hy
      exact Submodule.subset_span ⟨d', n, hf', x, by simpa using hx, rfl⟩
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | neg y _ hy => exact neg_mem hy

/-- An element of `M_f` lies in the degree-zero localization `M₍f₎` if and only if it lies in
the degree-zero graded piece of `M_f`. -/
theorem mem_degreeZeroLocalization_iff_mem_gradedPiece_zero {f : S} {d : ℕ} (hf : f ∈ 𝒜 d)
    (y : LocalizedModule.Away (R := S) f M) :
    y ∈ GradedModuleDegreeZeroLocalization 𝒜 𝒨 f ↔
      y ∈ DCAG.GradedLocalization.gradedPiece 𝒜 𝒨 f 0 :=
  ⟨mem_gradedPiece_zero_of_mem_degreeZeroLocalization 𝒜 𝒨 hf y,
    mem_degreeZeroLocalization_of_mem_gradedPiece_zero 𝒜 𝒨 y⟩

namespace AlgebraicGeometry.ProjectiveSpectrum.Proj

/-- The degree-zero localization at `f` of the ring shifted by `n` is the part of degree `n` of the
localization `S_f`. See also [EGA, II 8.2.7], [EGA, II 8.2.9]. -/
theorem degreeZeroLocalization_twistGrading_eq {f : S} {d : ℕ} (hf : f ∈ 𝒜 d) (n : ℤ)
    (y : LocalizedModule.Away (R := S) f S) :
    y ∈ GradedModuleDegreeZeroLocalization 𝒜 (twistGrading (S := S) 𝒜 n) f ↔
      y ∈ DCAG.GradedLocalization.gradedPiece 𝒜 (integerGrading (S := S) 𝒜) f n := by
  rw [mem_degreeZeroLocalization_iff_mem_gradedPiece_zero 𝒜 (twistGrading (S := S) 𝒜 n) hf y,
    DCAG.GradedLocalization.gradedPiece_shift 𝒜 (integerGrading (S := S) 𝒜) f n 0, zero_add]

end AlgebraicGeometry.ProjectiveSpectrum.Proj
