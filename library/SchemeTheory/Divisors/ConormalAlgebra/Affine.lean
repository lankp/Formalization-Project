/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalAlgebra/Affine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Powers of an ideal modulo the next power

For an ideal `I` of a commutative ring `R`, the base change of `Iⁿ` along `R ⟶ R / I` is `Iⁿ /
Iⁿ⁺¹`, compatibly with products.

## References

* [Stacks Project, Tag 0630](https://stacks.math.columbia.edu/tag/0630)
* [Stacks Project, Section 15.4](https://stacks.math.columbia.edu/tag/07VD)
-/

@[expose] public section

open scoped TensorProduct

namespace DCAG.Conormal

variable {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ)

section Surjective

variable {R' S : Type*} [CommRing R'] [CommRing S] [Algebra R' S]

/-- A surjective algebra map identifies `S` with `R ⧸ RingHom.ker (algebraMap R S)`,
`R`-linearly. -/
noncomputable def quotKerLinearEquiv (hS : Function.Surjective (algebraMap R' S)) :
    (R' ⧸ RingHom.ker (algebraMap R' S)) ≃ₗ[R'] S := by
  refine LinearEquiv.ofBijective
    ((RingHom.ker (algebraMap R' S)).liftQ (Algebra.linearMap R' S) le_rfl) ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  · intro s
    obtain ⟨r, hr⟩ := hS s
    exact ⟨Submodule.Quotient.mk r, hr⟩

/-- `quotKerLinearEquiv` sends the class of `r` to `algebraMap R' S r`. -/
@[simp]
theorem quotKerLinearEquiv_mk (hS : Function.Surjective (algebraMap R' S)) (r : R') :
    quotKerLinearEquiv hS (Ideal.Quotient.mk (RingHom.ker (algebraMap R' S)) r) =
      algebraMap R' S r := rfl

end Surjective

end DCAG.Conormal

end
