/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/AffineBlowup/Valuation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.GroupTheory.MonoidLocalization.Away
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.OreLocalization.Ring

/-!
# The affine blowup algebra as a set of fractions

## Main definitions

* `affineBlowupAlgebra I a ha`: the subalgebra of the fractions `x / aⁿ` with `x ∈ Iⁿ` of
  `Localization.Away a`, for `a ∈ I`.
-/

@[expose] public section

namespace DCAG.AffineBlowup

open Localization

variable {R : Type*} [CommRing R]

private theorem add_mul_algebraMap_pow (a : R) (p : Away a) (q : Away a) (n : ℕ) (x : R)
    (hpx : p * (algebraMap R (Away a)) a ^ n = (algebraMap R (Away a)) x) (m : ℕ) (z : R)
    (hqz : q * (algebraMap R (Away a)) a ^ m = (algebraMap R (Away a)) z) :
    (p + q) * (algebraMap R (Away a)) a ^ (n + m) =
      (algebraMap R (Away a)) (x * a ^ m + z * a ^ n) := by
  rw [map_add, map_mul, map_mul, map_pow, map_pow, pow_add]
  calc (p + q) * ((algebraMap R (Localization.Away a) a) ^ n
        * (algebraMap R (Localization.Away a) a) ^ m)
      = (p * (algebraMap R (Localization.Away a) a) ^ n) * (algebraMap R (Localization.Away a)
          a) ^ m
        + (q * (algebraMap R (Localization.Away a) a) ^ m)
          * (algebraMap R (Localization.Away a) a) ^ n := by ring
    _ = (algebraMap R (Localization.Away a) x) * (algebraMap R (Localization.Away a) a) ^ m
        + (algebraMap R (Localization.Away a) z)
          * (algebraMap R (Localization.Away a) a) ^ n := by rw [hpx, hqz]

/-- The affine blowup algebra `R[I/a]` for `a ∈ I`: the subalgebra of the fractions `x/aⁿ` in
`Localization.Away a` with `x ∈ Iⁿ`. -/
noncomputable def affineBlowupAlgebra (I : Ideal R) (a : R) (ha : a ∈ I) :
    Subalgebra R (Localization.Away a) where
  carrier := { y | ∃ (n : ℕ) (x : R), x ∈ I ^ n ∧
      y * (algebraMap R (Localization.Away a) a) ^ n = algebraMap R (Localization.Away a) x }
  one_mem' := ⟨0, 1, by simp, by simp⟩
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  mul_mem' := by
    rintro p q ⟨n, x, hx, hpx⟩ ⟨m, z, hz, hqz⟩
    refine ⟨n + m, x * z, by rw [pow_add]; exact Ideal.mul_mem_mul hx hz, ?_⟩
    rw [map_mul, pow_add]
    calc p * q * ((algebraMap R (Localization.Away a) a) ^ n
          * (algebraMap R (Localization.Away a) a) ^ m)
        = (p * (algebraMap R (Localization.Away a) a) ^ n)
            * (q * (algebraMap R (Localization.Away a) a) ^ m) := by ring
      _ = (algebraMap R (Localization.Away a) x) * (algebraMap R (Localization.Away a)
          z) := by rw [hpx, hqz]
  add_mem' := by
    rintro p q ⟨n, x, hx, hpx⟩ ⟨m, z, hz, hqz⟩
    have ham : a ^ m ∈ I ^ m := Ideal.pow_mem_pow ha m
    have han : a ^ n ∈ I ^ n := Ideal.pow_mem_pow ha n
    refine ⟨n + m, x * a ^ m + z * a ^ n, ?_, ?_⟩
    · refine Ideal.add_mem _ ?_ ?_
      · rw [pow_add]; exact Ideal.mul_mem_mul hx ham
      · rw [pow_add, mul_comm (I ^ n)]; exact Ideal.mul_mem_mul hz han
    · exact add_mul_algebraMap_pow a p q n x hpx m z hqz
  algebraMap_mem' := by
    intro r
    exact ⟨0, r, by simp, by simp⟩

end DCAG.AffineBlowup
