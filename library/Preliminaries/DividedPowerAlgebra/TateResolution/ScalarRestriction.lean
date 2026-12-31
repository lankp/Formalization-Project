/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/ScalarRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.Basic

/-!
# Restriction of scalars for graded algebras with divided powers

A grading by $R$-submodules is a grading by $S$-submodules for a ring $S$ over which $R$ is an
algebra, with the same divided powers.

## Main definitions

* `DividedPowers.TateResolution.restrictGrade`: the grading by $S$-submodules.
* `DividedPowers.TateResolution.DividedPowerStructure.restrictScalars`: its divided powers.

## References

* [Stacks Project, Tag 09PG](https://stacks.math.columbia.edu/tag/09PG)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w

variable {R : Type u} {M : Type v} (S : Type w) [CommRing R] [Ring M] [Algebra R M]
  [CommRing S] [Algebra S M] [Module S R] [IsScalarTower S R M]

/-- The grading by $S$-submodules given by a grading by $R$-submodules. -/
def restrictGrade (𝒜 : ℕ → Submodule R M) (i : ℕ) : Submodule S M :=
  (𝒜 i).restrictScalars S

/-- The components have the same elements. -/
@[simp]
theorem mem_restrictGrade (𝒜 : ℕ → Submodule R M) (i : ℕ) (x : M) :
    x ∈ restrictGrade S 𝒜 i ↔ x ∈ 𝒜 i := Iff.rfl

/-- The restricted grading makes the ring a graded $S$-algebra. -/
noncomputable instance instGradedAlgebraRestrictGrade (𝒜 : ℕ → Submodule R M)
    [GradedAlgebra 𝒜] : GradedAlgebra (restrictGrade S 𝒜) where
  one_mem := SetLike.one_mem_graded 𝒜
  mul_mem := by
    intro i j x y hx hy
    exact SetLike.mul_mem_graded (A := 𝒜) hx hy
  decompose' := DirectSum.decompose 𝒜
  left_inv := DirectSum.Decomposition.left_inv (ℳ := 𝒜)
  right_inv := DirectSum.Decomposition.right_inv (ℳ := 𝒜)

/-- The restricted grading is strictly graded-commutative. -/
instance instIsStrictlyGradedCommRestrictGrade (𝒜 : ℕ → Submodule R M)
    [IsStrictlyGradedComm 𝒜] : IsStrictlyGradedComm (restrictGrade S 𝒜) where
  graded_comm hx hy := by
    rw [IsStrictlyGradedComm.graded_comm (𝒜 := 𝒜) hx hy, neg_one_pow_smul (R := R),
      neg_one_pow_smul (R := S)]
  odd_sq_zero hx := IsStrictlyGradedComm.odd_sq_zero (𝒜 := 𝒜) hx

/-- The positive even part is the same. -/
theorem mem_positiveEvenPart_restrictGrade (𝒜 : ℕ → Submodule R M) (x : M) :
    x ∈ positiveEvenPart (restrictGrade S 𝒜) ↔ x ∈ positiveEvenPart 𝒜 :=
  (SetLike.ext_iff.1 (Submodule.restrictScalars_iSup S fun d ↦ 𝒜 (2 * (d + 1))) x).symm

/-- The even part is the same. -/
theorem mem_evenPart_restrictGrade (𝒜 : ℕ → Submodule R M) (x : M) :
    x ∈ evenPart (restrictGrade S 𝒜) ↔ x ∈ evenPart 𝒜 :=
  (SetLike.ext_iff.1 (Submodule.restrictScalars_iSup S fun d ↦ 𝒜 (2 * d)) x).symm

namespace DividedPowerStructure

/-- The divided powers for the restricted grading. -/
def restrictScalars {𝒜 : ℕ → Submodule R M} [GradedAlgebra 𝒜]
    [IsStrictlyGradedComm 𝒜] (γ : DividedPowerStructure 𝒜) :
    DividedPowerStructure (restrictGrade S 𝒜) where
  dpow := γ.dpow
  dpow_null hx := γ.dpow_null fun h ↦
    hx ((mem_positiveEvenPart_restrictGrade S 𝒜 _).2 h)
  dpow_zero hx := γ.dpow_zero ((mem_positiveEvenPart_restrictGrade S 𝒜 _).1 hx)
  dpow_one hx := γ.dpow_one ((mem_positiveEvenPart_restrictGrade S 𝒜 _).1 hx)
  dpow_mem hn hx := (mem_positiveEvenPart_restrictGrade S 𝒜 _).2
    (γ.dpow_mem hn ((mem_positiveEvenPart_restrictGrade S 𝒜 _).1 hx))
  dpow_mem_grade hn hx hd := γ.dpow_mem_grade hn
    ((mem_positiveEvenPart_restrictGrade S 𝒜 _).1 hx) hd
  dpow_mul hx := γ.dpow_mul ((mem_positiveEvenPart_restrictGrade S 𝒜 _).1 hx)
  dpow_mul_even hn hx hy := γ.dpow_mul_even hn
    ((mem_evenPart_restrictGrade S 𝒜 _).1 hx)
    ((mem_positiveEvenPart_restrictGrade S 𝒜 _).1 hy)
  dpow_mul_odd hn hx hy := γ.dpow_mul_odd hn hx hy
  dpow_add hx hy := γ.dpow_add ((mem_positiveEvenPart_restrictGrade S 𝒜 _).1 hx)
    ((mem_positiveEvenPart_restrictGrade S 𝒜 _).1 hy)
  dpow_dpow hm hn hx := γ.dpow_dpow hm hn
    ((mem_positiveEvenPart_restrictGrade S 𝒜 _).1 hx)

/-- The operations are the same. -/
@[simp]
theorem restrictScalars_dpow {𝒜 : ℕ → Submodule R M} [GradedAlgebra 𝒜]
    [IsStrictlyGradedComm 𝒜] (γ : DividedPowerStructure 𝒜) :
    (γ.restrictScalars S).dpow = γ.dpow := rfl

end DividedPowerStructure

end DividedPowers.TateResolution
