/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Koszul/TorComparison/Determinant.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# The top exterior power of a free module and the determinant

Let `M` be a free module of rank `n` with a basis `b`. The top exterior power of `M` is free of rank
one, and its coordinate with respect to `b` sends `v₁ ∧ ⋯ ∧ vₙ` to the determinant of the `v_i`.

## Main results

* `exteriorPower.ιMultiDual_top_ιMulti`: the statement above.
* `exteriorPower.ιMultiDual_top_injective`: the coordinate is injective.

## References

* [Stacks Project, Tag 0624](https://stacks.math.columbia.edu/tag/0624)
-/

@[expose] public noncomputable section

universe u v

namespace exteriorPower

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}

/-- The only subset of `Fin n` with `n` elements is the whole set. -/
theorem eq_univ_powersetCard (t : Set.powersetCard (Fin n) n) :
    t = (⟨Finset.univ, by simp⟩ : Set.powersetCard (Fin n) n) :=
  Set.powersetCard.eq_iff_subset.mpr (Finset.subset_univ _)

/-- The increasing enumeration of `Fin n` is the identity. -/
theorem ofFinEmbEquiv_symm_univ_apply (i : Fin n) :
    Set.powersetCard.ofFinEmbEquiv.symm
      (⟨Finset.univ, by simp⟩ : Set.powersetCard (Fin n) n) i = i := by
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  exact congrFun
    (Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin n)))
      (by simp) (fun _ ↦ Finset.mem_univ _) strictMono_id).symm i

/-- The coordinate of the top exterior power given by a basis `b` sends `v₁ ∧ ⋯ ∧ vₙ` to the
determinant of the `v_i` with respect to `b`. -/
theorem ιMultiDual_top_ιMulti (b : Module.Basis (Fin n) R M)
    (t : Set.powersetCard (Fin n) n) (v : Fin n → M) :
    ιMultiDual R n b t (ιMulti R n v) = b.det v := by
  rw [ιMultiDual_apply_ιMulti, Module.Basis.det_apply, ← Matrix.det_transpose]
  congr 1 with i j
  rw [Matrix.transpose_apply, Matrix.of_apply, eq_univ_powersetCard t,
    ofFinEmbEquiv_symm_univ_apply, Module.Basis.coord_apply, Module.Basis.toMatrix_apply]

/-- The coordinate of the top exterior power given by a basis is injective. -/
theorem ιMultiDual_top_injective (b : Module.Basis (Fin n) R M)
    (t : Set.powersetCard (Fin n) n) :
    Function.Injective (ιMultiDual R n b t) := by
  intro x y hxy
  apply (b.exteriorPower n).repr.injective
  refine Finsupp.ext fun s ↦ ?_
  have hs : s = t := (eq_univ_powersetCard s).trans (eq_univ_powersetCard t).symm
  subst hs
  have hco := LinearMap.congr_fun (basis_coord (R := R) (M := M) n b s)
  exact (hco x).trans (hxy.trans (hco y).symm)

end exteriorPower
