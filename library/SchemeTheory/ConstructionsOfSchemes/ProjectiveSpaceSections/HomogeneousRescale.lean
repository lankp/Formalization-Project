/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpaceSections/HomogeneousRescale.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Rescaling the variables of a homogeneous polynomial

The value of a homogeneous polynomial of degree `n` at `u * v k` is `uⁿ` times its value at `v k`.

## Main results

* `eval₂_const_mul`: the value of a homogeneous polynomial of degree `n` at `u * v k` is `uⁿ` times
  its value at `v k`.
* `eval₂Hom_const_mul`: `eval₂_const_mul` for the ring homomorphism `MvPolynomial.eval₂Hom`.

## References

* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
-/

@[expose] public section

namespace MvPolynomial.IsHomogeneous

variable {σ R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The value of a homogeneous polynomial of degree `n` at `u * v k` is `uⁿ` times its value at `v
k`. -/
theorem eval₂_const_mul {φ : MvPolynomial σ R} {n : ℕ} (hφ : φ.IsHomogeneous n) (g : R →+* S)
    (v : σ → S) (u : S) :
    MvPolynomial.eval₂ g (fun k ↦ u * v k) φ = u ^ n * MvPolynomial.eval₂ g v φ := by
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [hφ.degree_eq_sum_deg_support hd, ← Finset.prod_pow_eq_pow_sum]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

/-- `eval₂_const_mul` for the ring homomorphism `MvPolynomial.eval₂Hom`. -/
theorem eval₂Hom_const_mul {φ : MvPolynomial σ R} {n : ℕ} (hφ : φ.IsHomogeneous n) (g : R →+* S)
    (v : σ → S) (u : S) :
    MvPolynomial.eval₂Hom g (fun k ↦ u * v k) φ = u ^ n * MvPolynomial.eval₂Hom g v φ :=
  hφ.eval₂_const_mul g v u

end MvPolynomial.IsHomogeneous

end
