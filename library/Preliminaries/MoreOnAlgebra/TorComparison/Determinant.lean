/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Koszul/TorComparison/Determinant.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# The top exterior power of an endomorphism is its determinant

Let `M` be a free module of rank `n` over a commutative ring `R`. The top exterior power
`⋀ⁿ M` is then free of rank one, and the functorial map `⋀ⁿ φ = exteriorPower.map n φ` induced
by an endomorphism `φ` of `M` is multiplication by the scalar `det φ`.

This is the comparison that identifies the degree-`n` component of a map of Koszul complexes
`K_•(f₁, …, f_n) → K_•(g₁, …, g_n)` coming from a relation `fᵢ = ∑ⱼ gᵢⱼ gⱼ` with the
determinant `det (gᵢⱼ)`: by [Stacks, Tag 0624] the map of complexes is `⋀(ψ)` for the linear map
`ψ` with matrix `(gᵢⱼ)`, and in top degree `⋀ⁿ ψ` is multiplication by `det (gᵢⱼ)`.

Mathlib's `exteriorPower` API has no determinant lemma; `Mathlib.LinearAlgebra.Determinant`
relates determinants to the alternating form `Basis.det` but not to `exteriorPower.map`. The
bridge below is `exteriorPower.ιMultiDual`, which for the top power is the single coordinate of
the rank-one basis `Module.Basis.exteriorPower` and sends `ιMulti R n v` to `b.det v`.

## Main results

* `exteriorPower.ιMultiDual_top_ιMulti`: for the top power, `ιMultiDual` evaluated on a wedge
  `v₁ ∧ ⋯ ∧ vₙ` is the alternating form `Module.Basis.det`.

## References

* [Stacks Project, Tag 0624](https://stacks.math.columbia.edu/tag/0624)
-/

@[expose] public noncomputable section

universe u v

namespace exteriorPower

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}

/-- The only subset of `Fin n` of cardinality `n` is `Finset.univ`. -/
theorem eq_univ_powersetCard (t : Set.powersetCard (Fin n) n) :
    t = (⟨Finset.univ, by simp⟩ : Set.powersetCard (Fin n) n) :=
  Set.powersetCard.eq_iff_subset.mpr (Finset.subset_univ _)

/-- The enumeration of `Finset.univ : Finset (Fin n)` in increasing order is the identity. -/
theorem ofFinEmbEquiv_symm_univ_apply (i : Fin n) :
    Set.powersetCard.ofFinEmbEquiv.symm
      (⟨Finset.univ, by simp⟩ : Set.powersetCard (Fin n) n) i = i := by
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  exact congrFun
    (Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin n)))
      (by simp) (fun _ => Finset.mem_univ _) strictMono_id).symm i

/-- **The top exterior power pairs to `Basis.det`.** For `b` a basis of `M` indexed by `Fin n`,
the linear form `exteriorPower.ιMultiDual R n b t` on the top exterior power `⋀ⁿ M` sends the
wedge `v₁ ∧ ⋯ ∧ vₙ` to `b.det v`. -/
theorem ιMultiDual_top_ιMulti (b : Module.Basis (Fin n) R M)
    (t : Set.powersetCard (Fin n) n) (v : Fin n → M) :
    ιMultiDual R n b t (ιMulti R n v) = b.det v := by
  rw [ιMultiDual_apply_ιMulti, Module.Basis.det_apply, ← Matrix.det_transpose]
  congr 1 with i j
  rw [Matrix.transpose_apply, Matrix.of_apply, eq_univ_powersetCard t,
    ofFinEmbEquiv_symm_univ_apply, Module.Basis.coord_apply, Module.Basis.toMatrix_apply]

/-- The single coordinate of the rank-one basis of the top exterior power is injective. -/
theorem ιMultiDual_top_injective (b : Module.Basis (Fin n) R M)
    (t : Set.powersetCard (Fin n) n) :
    Function.Injective (ιMultiDual R n b t) := by
  intro x y hxy
  apply (b.exteriorPower n).repr.injective
  refine Finsupp.ext fun s => ?_
  have hs : s = t := (eq_univ_powersetCard s).trans (eq_univ_powersetCard t).symm
  subst hs
  have hco := LinearMap.congr_fun (basis_coord (R := R) (M := M) n b s)
  exact (hco x).trans (hxy.trans (hco y).symm)

end exteriorPower

end
