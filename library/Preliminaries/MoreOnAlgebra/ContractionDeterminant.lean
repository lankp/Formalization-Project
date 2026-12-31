/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Koszul/ContractionDeterminant.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.IteratedContraction
import Preliminaries.MoreOnAlgebra.Spaces.AlternatingCech.ExteriorPower

/-!
# Iterated contraction and the pairing of exterior powers

Let `E` be a module over a commutative ring `R`. The contraction of `v₁ ∧ ⋯ ∧ vₙ` by linear forms
`φ₁, …, φₙ`, one after the other, is the determinant `det (φᵢ(vⱼ))`. So the linear form on `⋀ⁿ E`
given by the iterated contraction is the image of `φ₁ ∧ ⋯ ∧ φₙ` under the pairing
`exteriorPower.pairingDual` of Mathlib.

## Main definitions

* `Koszul.listContractionDual`: the linear form on `⋀ⁿ E` given by the iterated contraction.

## Main results

* `Koszul.listContraction_ofFn_ιMulti`: the formula with the determinant.
* `Koszul.pairingDual_ιMulti`: the iterated contraction is the pairing.
* `Koszul.eq_pairingDual`: the pairing is determined by its values on products of linear forms.

## Implementation notes

The contraction by the first entry of the list is applied first. Mathlib's formula for the pairing
has the transposed matrix.

## References

* [Stacks Project, Tag 0BQY](https://stacks.math.columbia.edu/tag/0BQY)
* [Stacks Project, Tag 0622](https://stacks.math.columbia.edu/tag/0622)
-/

@[expose] public section

open scoped ExteriorAlgebra

namespace Koszul

universe u v

variable {R : Type u} [CommRing R] {E : Type v} [AddCommGroup E] [Module R E]

/-- The contraction of `v₁ ∧ ⋯ ∧ vₙ` by `φ₁, …, φₙ`, one after the other, is `det (φᵢ(vⱼ))`, as an
element of `⋀⁰ E`. -/
theorem listContraction_ofFn_ιMulti (n : ℕ) (f : Fin n → Module.Dual R E) (v : Fin n → E) :
    listContraction (List.ofFn f) (ExteriorAlgebra.ιMulti R n v) =
      algebraMap R (ExteriorAlgebra R E) (Matrix.of fun i j ↦ f i (v j)).det := by
  induction n with
  | zero =>
    rw [List.ofFn_zero, listContraction_nil, LinearMap.id_apply,
      ExteriorAlgebra.ιMulti_zero_apply, Matrix.det_isEmpty, map_one]
  | succ n ih =>
    rw [List.ofFn_succ, listContraction_cons_apply,
      exteriorPower.contractLeft_ιMulti (f 0) n v, Matrix.det_succ_row_zero]
    simp only [map_sum, map_smul, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub : (Matrix.of fun i j ↦ f i (v j)).submatrix Fin.succ k.succAbove =
        Matrix.of fun i j ↦ f i.succ ((v ∘ k.succAbove) j) := rfl
    rw [hsub, ih (fun i ↦ f i.succ) (v ∘ k.succAbove), Algebra.smul_def, ← map_mul]

/-- The linear form on `⋀ⁿ E` given by the contraction by the entries of a list of linear forms on
`E`, one after the other, and the projection of the exterior algebra to degree zero. -/
noncomputable def listContractionDual (n : ℕ) (l : List (Module.Dual R E)) :
    Module.Dual R (⋀[R]^n E) :=
  (ExteriorAlgebra.algebraMapInv (R := R) (M := E)).toLinearMap.comp
    ((listContraction l).comp (⋀[R]^n E).subtype)

/-- The value of `Koszul.listContractionDual` is the part of degree zero of the iterated
contraction. -/
@[simp]
theorem listContractionDual_apply (n : ℕ) (l : List (Module.Dual R E)) (x : ⋀[R]^n E) :
    listContractionDual n l x =
      ExteriorAlgebra.algebraMapInv (listContraction l (x : ExteriorAlgebra R E)) := rfl

/-- The value of the linear form given by `φ₁, …, φₙ` at `v₁ ∧ ⋯ ∧ vₙ` is `det (φᵢ(vⱼ))`. -/
theorem listContractionDual_ofFn_ιMulti (n : ℕ) (f : Fin n → Module.Dual R E) (v : Fin n → E) :
    listContractionDual n (List.ofFn f) (exteriorPower.ιMulti R n v) =
      (Matrix.of fun i j ↦ f i (v j)).det := by
  rw [listContractionDual_apply, exteriorPower.ιMulti_apply_coe, listContraction_ofFn_ιMulti]
  exact ExteriorAlgebra.algebraMap_leftInverse E _

/-- The image of `φ₁ ∧ ⋯ ∧ φₙ` under `exteriorPower.pairingDual` is the iterated contraction by
`φ₁, …, φₙ`. -/
theorem pairingDual_ιMulti (n : ℕ) (f : Fin n → Module.Dual R E) :
    exteriorPower.pairingDual R E n (exteriorPower.ιMulti R n f) =
      listContractionDual n (List.ofFn f) := by
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
  have htr : Matrix.transpose (Matrix.of fun i j ↦ f i (v j) : Matrix (Fin n) (Fin n) R) =
      Matrix.of fun i j ↦ f j (v i) := rfl
  rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply,
    exteriorPower.pairingDual_ιMulti_ιMulti, listContractionDual_ofFn_ιMulti, ← htr,
    Matrix.det_transpose]

/-- A linear map from `⋀ⁿ(E^∨)` to `(⋀ⁿ E)^∨` that takes each `φ₁ ∧ ⋯ ∧ φₙ` to the iterated
contraction by `φ₁, …, φₙ` is `exteriorPower.pairingDual`. -/
theorem eq_pairingDual (n : ℕ)
    (Φ : ⋀[R]^n (Module.Dual R E) →ₗ[R] Module.Dual R (⋀[R]^n E))
    (hΦ : ∀ f : Fin n → Module.Dual R E,
      Φ (exteriorPower.ιMulti R n f) = listContractionDual n (List.ofFn f)) :
    Φ = exteriorPower.pairingDual R E n := by
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun f ↦ ?_)
  rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply, hΦ,
    pairingDual_ιMulti]

end Koszul
