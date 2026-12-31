/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/DegreeZeroCore.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.Basic

/-!
# Commutative algebras in degree zero

A commutative $R$-algebra $P$ is a graded algebra with $P$ in degree zero and zero in positive
degrees. Its positive even part is zero, so it has unique divided powers.

## Main definitions

* `DividedPowers.TateResolution.degreeZeroGrade`: the grading.
* `DividedPowers.TateResolution.degreeZeroDividedPowers`: the divided powers.

## References

* [Stacks Project, Tag 09PG](https://stacks.math.columbia.edu/tag/09PG)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v

open scoped DirectSum

section Grading

variable (R : Type u) (P : Type v) [CommRing R] [Ring P] [Algebra R P]

/-- The grading of an algebra concentrated in degree zero. -/
def degreeZeroGrade : ℕ → Submodule R P
  | 0 => ⊤
  | _ + 1 => ⊥

/-- The part of degree zero is the algebra. -/
@[simp]
theorem degreeZeroGrade_zero : degreeZeroGrade R P 0 = ⊤ := rfl

/-- The parts of positive degree are zero. -/
@[simp]
theorem degreeZeroGrade_succ (n : ℕ) : degreeZeroGrade R P (n + 1) = ⊥ := rfl

/-- Every element has degree zero. -/
theorem mem_degreeZeroGrade_zero (x : P) : x ∈ degreeZeroGrade R P 0 :=
  Submodule.mem_top

/-- The part of degree $n \neq 0$ is zero. -/
theorem degreeZeroGrade_eq_bot {n : ℕ} (hn : n ≠ 0) : degreeZeroGrade R P n = ⊥ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rfl

/-- An element of degree $n \neq 0$ is zero. -/
theorem eq_zero_of_mem_degreeZeroGrade {n : ℕ} (hn : n ≠ 0) {x : P}
    (hx : x ∈ degreeZeroGrade R P n) : x = 0 := by
  rwa [degreeZeroGrade_eq_bot R P hn] at hx

/-- The grading is compatible with the multiplication. -/
instance instGradedMonoidDegreeZeroGrade :
    SetLike.GradedMonoid (degreeZeroGrade R P) where
  one_mem := mem_degreeZeroGrade_zero R P 1
  mul_mem := by
    rintro (_ | i) (_ | j) x y hx hy
    · exact mem_degreeZeroGrade_zero R P _
    · rw [eq_zero_of_mem_degreeZeroGrade R P j.succ_ne_zero hy, mul_zero]
      exact Submodule.zero_mem _
    all_goals
      rw [eq_zero_of_mem_degreeZeroGrade R P i.succ_ne_zero hx, zero_mul]
      exact Submodule.zero_mem _

/-- The homomorphism that places an element in degree zero. -/
noncomputable def degreeZeroDecompose :
    P →+ ⨁ n, degreeZeroGrade R P n :=
  (DirectSum.of (fun n ↦ (degreeZeroGrade R P n : Submodule R P)) 0).comp
    (AddMonoidHom.mk' (fun x : P ↦ (⟨x, mem_degreeZeroGrade_zero R P x⟩ :
      degreeZeroGrade R P 0)) fun _ _ ↦ rfl)

/-- An algebra concentrated in degree zero is a graded algebra. -/
noncomputable instance instGradedAlgebraDegreeZeroGrade :
    GradedAlgebra (degreeZeroGrade R P) where
  __ := instGradedMonoidDegreeZeroGrade R P
  __ := DirectSum.Decomposition.ofAddHom (degreeZeroGrade R P) (degreeZeroDecompose R P)
    (AddMonoidHom.ext fun _ ↦ DirectSum.coeAddMonoidHom_of (degreeZeroGrade R P) 0 _)
    (by
      refine DirectSum.addHom_ext fun n x ↦ ?_
      rcases n with _ | n
      · exact congrArg (degreeZeroDecompose R P)
          (DirectSum.coeAddMonoidHom_of (degreeZeroGrade R P) 0 x)
      · obtain rfl : x = 0 := Subtype.ext (eq_zero_of_mem_degreeZeroGrade R P n.succ_ne_zero x.2)
        simp only [map_zero])

/-- A homomorphism into the part of degree $0$ preserves degrees. -/
theorem map_mem_of_mem_degreeZeroGrade {A F : Type*} [Ring A] [Algebra R A] [FunLike F P A]
    [AddMonoidHomClass F P A] {Aᵢ : ℕ → Submodule R A} (f : F) (hf : ∀ p, f p ∈ Aᵢ 0) (m : ℕ)
    (p : P) (hp : p ∈ degreeZeroGrade R P m) : f p ∈ Aᵢ m := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact hf p
  · rw [eq_zero_of_mem_degreeZeroGrade R P hm hp, map_zero]
    exact Submodule.zero_mem _

/-- The positive even part of an algebra concentrated in degree zero is zero. -/
theorem positiveEvenPart_degreeZeroGrade :
    positiveEvenPart (degreeZeroGrade R P) = ⊥ :=
  le_bot_iff.1 (iSup_le fun d ↦ (degreeZeroGrade_eq_bot R P (by lia : 2 * (d + 1) ≠ 0)).le)

/-- An element of the positive even part is zero. -/
theorem eq_zero_of_mem_positiveEvenPart_degreeZeroGrade {x : P}
    (hx : x ∈ positiveEvenPart (degreeZeroGrade R P)) : x = 0 := by
  rwa [positiveEvenPart_degreeZeroGrade R P] at hx

end Grading

variable (R : Type u) (P : Type v) [CommRing R] [CommRing P] [Algebra R P]

/-- A commutative algebra in degree zero is strictly graded-commutative. -/
instance instIsStrictlyGradedCommDegreeZeroGrade :
    IsStrictlyGradedComm (degreeZeroGrade R P) where
  graded_comm := by
    rintro (_ | i) (_ | j) x y hx hy
    · rw [Nat.mul_zero, pow_zero, one_smul, mul_comm]
    · simp [eq_zero_of_mem_degreeZeroGrade R P j.succ_ne_zero hy]
    all_goals simp [eq_zero_of_mem_degreeZeroGrade R P i.succ_ne_zero hx]
  odd_sq_zero hx := by
    rw [eq_zero_of_mem_degreeZeroGrade R P (Nat.succ_ne_zero _) hx, zero_pow two_ne_zero]

/-- The divided powers of a commutative algebra in degree zero: $\gamma_0(0) = 1$, and all other
values are zero. -/
noncomputable def degreeZeroDividedPowers :
    DividedPowerStructure (degreeZeroGrade R P) :=
  dividedPowerStructureOfPositiveEvenPartEqBot _ (positiveEvenPart_degreeZeroGrade R P)

end DividedPowers.TateResolution
