/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/NonZeroDivisors.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Nonzerodivisors in a flat algebra

A nonzerodivisor of `A` maps to a nonzerodivisor of a flat `A`-algebra.
-/

@[expose] public section

open scoped nonZeroDivisors

/-- A flat algebra carries the nonzerodivisors of the base ring to nonzerodivisors. See also
[EGA, IV 20.6.9], [EGA, IV 21.15.7], [SGA, 1 IV 1.3], [SGA, 3 VIB 12.8], [EGA, 0 6.3.4]. -/
theorem algebraMap_mem_nonZeroDivisors_of_flat {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Flat A B] {a : A} (ha : a ∈ A⁰) : algebraMap A B a ∈ B⁰ := by
  have hreg : IsSMulRegular B a :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (R := A) (M := B) ha
  rw [mem_nonZeroDivisors_iff_right]
  intro b hb
  exact hreg (by simpa [Algebra.smul_def, mul_comm] using hb)
