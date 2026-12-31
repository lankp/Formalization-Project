/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/TransformedDiagonal/Situation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Pairings that present a group as a tensor product

Let `M` and `N` be modules over a commutative ring `k` and `P` an abelian group. A map `M × N → P`
extends to an additive map `p` on the free abelian group on `M × N`. It is a tensor pairing if `p`
is surjective and its kernel is that of `ℤ[M × N] → M ⊗ₖ N`, so that `p` identifies `M ⊗ₖ N` with
`P`.

## Main definitions

* `AlgebraicGeometry.freeAbelianGroupToTensor`: the map `ℤ[M × N] → M ⊗ₖ N`.
* `AlgebraicGeometry.IsTensorPairing`: the property.

## Main results

* `AlgebraicGeometry.IsTensorPairing.of_injective_of_bijective`: it may be checked after an
  injective additive map out of `P`.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry

open TensorProduct

variable (k : Type*) [CommRing k] (M N : Type*) [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N]

/-- The additive map from the free abelian group on `M × N` to `M ⊗ₖ N` that takes the generator
`(m, n)` to `m ⊗ n`. -/
def freeAbelianGroupToTensor : FreeAbelianGroup (M × N) →+ M ⊗[k] N :=
  FreeAbelianGroup.lift fun p ↦ p.1 ⊗ₜ[k] p.2

/-- The generator `(m, n)` goes to `m ⊗ n`. -/
@[simp]
theorem freeAbelianGroupToTensor_of (p : M × N) :
    freeAbelianGroupToTensor k M N (FreeAbelianGroup.of p) = p.1 ⊗ₜ[k] p.2 :=
  FreeAbelianGroup.lift_apply_of _ _

/-- The map `ℤ[M × N] → M ⊗ₖ N` is surjective. -/
theorem surjective_freeAbelianGroupToTensor :
    Function.Surjective (freeAbelianGroupToTensor k M N) := by
  rw [← AddMonoidHom.range_eq_top, eq_top_iff]
  intro t _
  induction t using TensorProduct.inductionOn with
  | tmul m n => exact ⟨FreeAbelianGroup.of (m, n), freeAbelianGroupToTensor_of k M N (m, n)⟩
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)

/-- An additive map `p : ℤ[M × N] → P` is a tensor pairing over `k` if it is surjective and has the
kernel of `ℤ[M × N] → M ⊗ₖ N`. -/
structure IsTensorPairing {P : Type*} [AddCommGroup P]
    (p : FreeAbelianGroup (M × N) →+ P) : Prop where
  /-- Every element of `P` is an integral combination of values of the pairing. -/
  surjective : Function.Surjective p
  /-- The relations among the values are the `k`-bilinear ones. -/
  ker_eq : p.ker = (freeAbelianGroupToTensor k M N).ker

variable {k M N}

/-- An additive map `p : ℤ[M × N] → P` is a tensor pairing if there are an injective additive map
`D : P → Q` and a bijective one `Θ : M ⊗ₖ N → Q` with `D (p (m, n)) = Θ (m ⊗ n)`. -/
theorem IsTensorPairing.of_injective_of_bijective {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]
    {p : FreeAbelianGroup (M × N) →+ P} (D : P → Q) (Θ : M ⊗[k] N →+ Q)
    (hadd : ∀ x y, D (x + y) = D x + D y) (hD : Function.Injective D) (hΘ : Function.Bijective Θ)
    (h : ∀ m n, D (p (FreeAbelianGroup.of (m, n))) = Θ (m ⊗ₜ[k] n)) : IsTensorPairing k M N p := by
  let D' := AddMonoidHom.mk' D hadd
  have hsq : D'.comp p = Θ.comp (freeAbelianGroupToTensor k M N) := by
    ext ⟨m, n⟩
    simpa using show D' (p (FreeAbelianGroup.of (m, n))) = _ from h m n
  refine ⟨fun x ↦ ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hΘ.2 (D x)
    obtain ⟨u, rfl⟩ := surjective_freeAbelianGroupToTensor k M N t
    exact ⟨u, hD ((DFunLike.congr_fun hsq u).trans ht)⟩
  · ext u
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, ← map_eq_zero_iff D' hD,
      ← map_eq_zero_iff Θ hΘ.1]
    exact Eq.congr_left (DFunLike.congr_fun hsq u)

end AlgebraicGeometry
