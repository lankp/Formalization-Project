/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Blowup/StrictTransformBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# The strict transform and base change

Let `a ∈ I ⊆ R`, `A` an `R`-algebra and `M` an `A`-module. The strict transform of `M` is
`R[I/a] ⊗_R M` modulo the torsion for the powers of `a`.  It is isomorphic to the similar quotient
of `(A ⊗_R R[I/a]) ⊗_A M`.

## Main results

* `Submodule.mem_torsion'_powers_iff`: an element is torsion for the powers of `a` if and only if a
  power of `a` annihilates it.
* `Submodule.map_torsion'_powers`: a linear isomorphism maps this torsion onto the similar torsion.
* `Submodule.restrictScalars_torsion'_powers_algebraMap`: the torsion for the powers of the image of
  `a` in an algebra is that for the powers of `a`.

## References

* [Stacks Project, Tag 053H](https://stacks.math.columbia.edu/tag/053H)
-/

@[expose] public noncomputable section

open TensorProduct

universe u

/-! ### Torsion submodules for the powers of a scalar -/

namespace Submodule

variable {R : Type u} [CommRing R] {X Y : Type u} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y]

/-- Membership in the torsion submodule for the powers of `r` means being killed by a power
of `r`. -/
theorem mem_torsion'_powers_iff (r : R) (x : X) :
    x ∈ Submodule.torsion' R X (Submonoid.powers r) ↔ ∃ n : ℕ, r ^ n • x = 0 :=
  (Submodule.mem_torsion'_iff _ _).trans
    ⟨fun ⟨⟨_, n, rfl⟩, hc⟩ ↦ ⟨n, hc⟩, fun ⟨n, hn⟩ ↦ ⟨⟨r ^ n, n, rfl⟩, hn⟩⟩

/-- A linear equivalence carries torsion to torsion. -/
theorem map_torsion'_powers (r : R) (e : X ≃ₗ[R] Y) :
    (Submodule.torsion' R X (Submonoid.powers r)).map e.toLinearMap =
      Submodule.torsion' R Y (Submonoid.powers r) := by
  refine SetLike.ext fun y ↦ ?_
  rw [Submodule.mem_map_equiv, Submodule.mem_torsion'_powers_iff,
    Submodule.mem_torsion'_powers_iff]
  exact exists_congr fun n ↦ by rw [← e.symm.map_smul, LinearEquiv.map_eq_zero_iff]

variable (R) in
/-- For `B` an `R`-algebra and `X` a `B`-module, the `B`-submodule of elements killed by a power of
the image of `r : R` restricts to the `R`-submodule of elements killed by a power of `r`. -/
theorem restrictScalars_torsion'_powers_algebraMap {B : Type u} [CommRing B] [Algebra R B]
    [Module B X] [IsScalarTower R B X] (r : R) :
    (Submodule.torsion' B X (Submonoid.powers (algebraMap R B r))).restrictScalars R =
      Submodule.torsion' R X (Submonoid.powers r) := by
  refine SetLike.ext fun x ↦ ?_
  rw [Submodule.restrictScalars_mem, Submodule.mem_torsion'_powers_iff,
    Submodule.mem_torsion'_powers_iff]
  exact exists_congr fun n ↦ by simp only [← map_pow, algebraMap_smul]

end Submodule
