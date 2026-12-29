/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Blowup/StrictTransformBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TensorProduct.Maps
public import Preliminaries.CommutativeAlgebra.Blowup.Basic
public import Preliminaries.Tags.StacksAttribute

/-!
# The strict transform is the base change of a chart, modulo torsion

Let `R` be a commutative ring, `I ⊆ R` an ideal, `a ∈ I`, and `A` an `R`-algebra. The affine
blowup chart of `Spec R` attached to `a` is `Spec R[I/a]`, so the chart of the base change
`Spec A ×_{Spec R} Spec R[I/a]` is `Spec (A ⊗_R R[I/a])`, and for an `A`-module `M` the sections
of the pullback of `M` to that chart are the base change `(A ⊗_R R[I/a]) ⊗_A M`.

The ring-level strict transform `strictTransform I a M` of [Stacks, Tag 053H] is instead
`R[I/a] ⊗_R M` modulo its `a`-power torsion. This file identifies the two: the base change over
`A` of the chart's base-change ring cancels, `(A ⊗_R R[I/a]) ⊗_A M ≅ R[I/a] ⊗_R M`, and the
`a`-power torsion submodules correspond, so the two quotients agree.

The linearity obtained is over `R`. The left-hand side is a module over `A ⊗_R R[I/a]` and the
right-hand side over `R[I/a]`, and neither ring acts on the other side; `R` acts on both. That is
enough for the torsion submodules to correspond, because for an `R`-algebra `B` the `B`-torsion
of a `B`-module for the powers of the image of `a` is its `R`-torsion for the powers of `a`
(`Submodule.restrictScalars_torsion'_powers_algebraMap`).

## Main results

* `Submodule.mem_torsion'_powers_iff`: membership in the torsion submodule for the powers of a
  scalar means being killed by one of those powers.
* `Submodule.map_torsion'_powers`: a linear equivalence carries that torsion to that torsion.
* `Submodule.restrictScalars_torsion'_powers_algebraMap`: the torsion submodule for the powers of
  the image of a scalar, read over the base ring.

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
    ⟨fun ⟨⟨_, n, rfl⟩, hc⟩ => ⟨n, hc⟩, fun ⟨n, hn⟩ => ⟨⟨r ^ n, n, rfl⟩, hn⟩⟩

/-- **A linear equivalence carries torsion to torsion.** -/
theorem map_torsion'_powers (r : R) (e : X ≃ₗ[R] Y) :
    (Submodule.torsion' R X (Submonoid.powers r)).map e.toLinearMap =
      Submodule.torsion' R Y (Submonoid.powers r) := by
  refine SetLike.ext fun y => ?_
  rw [Submodule.mem_map_equiv, Submodule.mem_torsion'_powers_iff,
    Submodule.mem_torsion'_powers_iff]
  exact exists_congr fun n => by rw [← e.symm.map_smul, LinearEquiv.map_eq_zero_iff]

variable (R) in
/-- **The torsion for the powers of the image of a scalar, read over the base ring.** For `B` an
`R`-algebra and `X` a `B`-module, the `B`-submodule of elements killed by a power of the image of
`r : R` restricts to the `R`-submodule of elements killed by a power of `r`. -/
theorem restrictScalars_torsion'_powers_algebraMap {B : Type u} [CommRing B] [Algebra R B]
    [Module B X] [IsScalarTower R B X] (r : R) :
    (Submodule.torsion' B X (Submonoid.powers (algebraMap R B r))).restrictScalars R =
      Submodule.torsion' R X (Submonoid.powers r) := by
  refine SetLike.ext fun x => ?_
  rw [Submodule.restrictScalars_mem, Submodule.mem_torsion'_powers_iff,
    Submodule.mem_torsion'_powers_iff]
  exact exists_congr fun n => by simp only [← map_pow, algebraMap_smul]

end Submodule

end
