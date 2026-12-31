/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/FiniteFreeComplex/BoundedFreeComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.RingTheory.Extension.Presentation.Submersive
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Bounded complexes of finite free modules

## Main definitions

* `BoundedFreeComplex`: a complex `0 → R^{n_e} → ⋯ → R^{n_0}` of finite free modules, given by
  matrices.
* `BoundedFreeComplex.Exact`: exactness in positive degrees.
* `BoundedFreeComplex.Iso`: isomorphisms of such complexes.
* `BoundedFreeComplex.IsTrivial`: direct sums of complexes `R --id--> R` and `R`.

## References

* [Stacks Project, Tag 00MS](https://stacks.math.columbia.edu/tag/00MS)
-/

@[expose] public section

open Matrix

variable {R : Type*} [CommRing R]

/-- A complex `0 → R^{n_e} → R^{n_{e-1}} → ⋯ → R^{n_0}` of finite free `R`-modules, as in
Stacks Situation 10.102.1 (tag 00MS). The ranks are given by `n : ℕ → ℕ` with `n i = 0` for
`i > e`, and the differential `R^{n_{i+1}} → R^{n_i}` by the matrix
`φ i : Matrix (Fin (n i)) (Fin (n (i + 1))) R`. -/
@[stacks 00MS, sga "4½ Rapport 4.11"]
structure BoundedFreeComplex (R : Type*) [CommRing R] where
  /-- The top homological degree. -/
  e : ℕ
  /-- The rank in each homological degree. -/
  n : ℕ → ℕ
  /-- The differential out of degree `i + 1` into degree `i`, as a matrix. -/
  φ : ∀ i : ℕ, Matrix (Fin (n i)) (Fin (n (i + 1))) R
  /-- All ranks above `e` vanish. -/
  length : ∀ i, e < i → n i = 0
  /-- Consecutive differentials compose to zero. -/
  isComplex : ∀ i, φ i * φ (i + 1) = 0

namespace BoundedFreeComplex

/-- The complex is exact at `R^{n_e}, …, R^{n_1}`. -/
def Exact (C : BoundedFreeComplex R) : Prop :=
  ∀ i : ℕ, i ≤ C.e →
    LinearMap.ker (C.φ i).toLin' = LinearMap.range (C.φ (i + 1)).toLin'

/-- The differential `D.φ i` of a complex `D` with the same ranks as `C`, reindexed along
`hn : ∀ i, C.n i = D.n i` to a matrix with `C`'s index types. -/
def transportφ (C D : BoundedFreeComplex R) (hn : ∀ i, C.n i = D.n i) (i : ℕ) :
    Matrix (Fin (C.n i)) (Fin (C.n (i + 1))) R :=
  (D.φ i).submatrix (Fin.cast (hn i)) (Fin.cast (hn (i + 1)))

/-- An isomorphism of complexes `C ≅ D`: `C` and `D` have the same ranks, and there are invertible
matrices `P i` with `P i * D.φ i = C.φ i * P (i + 1)`, where `D.φ i` is reindexed by
`transportφ`. -/
structure Iso (C D : BoundedFreeComplex R) where
  /-- An isomorphism preserves ranks in each homological degree. -/
  hn : ∀ i, C.n i = D.n i
  /-- The degreewise change-of-basis matrix on `R^{n_i}`. -/
  P : ∀ i, Matrix (Fin (C.n i)) (Fin (C.n i)) R
  /-- Each change of basis is an `R`-linear isomorphism (invertible matrix). -/
  unit : ∀ i, IsUnit (P i).det
  /-- The squares commute with the differentials. -/
  comm : ∀ i, P i * transportφ C D hn i = C.φ i * P (i + 1)

end BoundedFreeComplex

/-- `M` is a *partial permutation matrix*: each entry is `0` or `1`, with at most one `1`
in each row and at most one `1` in each column. Up to permuting rows and columns these are
exactly the matrices of the form `[[I, 0], [0, 0]]`, i.e. block diagonals consisting of
`1`'s (identity blocks) and `0`'s. -/
def IsPartialPerm {a b : ℕ} (M : Matrix (Fin a) (Fin b) R) : Prop :=
  (∀ i j, M i j = 0 ∨ M i j = 1) ∧
  (∀ i j j', M i j = 1 → M i j' = 1 → j = j') ∧
  (∀ i i' j, M i j = 1 → M i' j = 1 → i = i')

/-- A complex is a *direct sum of trivial complexes* if every differential is a partial permutation
matrix: the standard bases then split it into complexes `R --id--> R` and `R`. -/
def BoundedFreeComplex.IsTrivial (D : BoundedFreeComplex R) : Prop :=
  ∀ i, IsPartialPerm (D.φ i)

namespace BoundedFreeComplex

/-- A matrix with no columns defines the zero map, so its range is `⊥`. -/
theorem range_eq_bot_of_zero_source {a b : ℕ} (hb : b = 0) (M : Matrix (Fin a) (Fin b) R) :
    LinearMap.range (M.toLin') = ⊥ := by
  subst hb
  rw [LinearMap.range_eq_bot]
  apply LinearMap.ext
  intro v
  rw [Subsingleton.elim v 0, map_zero, LinearMap.zero_apply]

/-- The exactness equation is preserved under reindexing the free modules along rank
equalities. -/
theorem exact_eqn_reindex {a b c a' b' c' : ℕ}
    (Mi : Matrix (Fin a) (Fin b) R) (Mi1 : Matrix (Fin b) (Fin c) R)
    (ea : Fin a' ≃ Fin a) (eb : Fin b' ≃ Fin b) (ec : Fin c' ≃ Fin c)
    (h : LinearMap.ker Mi.toLin' = LinearMap.range Mi1.toLin') :
    LinearMap.ker (Mi.submatrix ea eb).toLin' = LinearMap.range (Mi1.submatrix eb ec).toLin' := by
  have hi : (Mi.submatrix ea eb).toLin'
      = (LinearEquiv.funCongrLeft R R ea : (Fin a → R) ≃ₗ[R] (Fin a' → R)).toLinearMap
        ∘ₗ Mi.toLin'
        ∘ₗ (LinearEquiv.funCongrLeft R R eb.symm : (Fin b' → R) ≃ₗ[R] (Fin b → R)).toLinearMap := by
    rw [show ea = ⇑(ea : Fin a' ≃ Fin a) from rfl, show eb = ⇑(eb : Fin b' ≃ Fin b) from rfl,
        Matrix.toLin'_submatrix]; rfl
  have hi1 : (Mi1.submatrix eb ec).toLin'
      = (LinearEquiv.funCongrLeft R R eb : (Fin b → R) ≃ₗ[R] (Fin b' → R)).toLinearMap
        ∘ₗ Mi1.toLin'
        ∘ₗ (LinearEquiv.funCongrLeft R R ec.symm : (Fin c' → R) ≃ₗ[R] (Fin c → R)).toLinearMap := by
    rw [show eb = ⇑(eb : Fin b' ≃ Fin b) from rfl, show ec = ⇑(ec : Fin c' ≃ Fin c) from rfl,
        Matrix.toLin'_submatrix]; rfl
  rw [hi, hi1, LinearEquiv.ker_comp, LinearMap.ker_comp]
  rw [← LinearMap.comp_assoc, LinearEquiv.range_comp, LinearMap.range_comp]
  rw [h, Submodule.comap_equiv_eq_map_symm]
  congr 1

/-- A submatrix of a partial permutation matrix along injective row and column selections is
again a partial permutation matrix. -/
theorem isPartialPerm_submatrix {a b a' b' : ℕ} (M : Matrix (Fin a) (Fin b) R)
    (e : Fin a' ≃ Fin a) (e' : Fin b' ≃ Fin b) (hM : IsPartialPerm M) :
    IsPartialPerm (M.submatrix e e') := by
  obtain ⟨h01, hrow, hcol⟩ := hM
  refine ⟨fun i j ↦ h01 _ _, ?_, ?_⟩
  · intro i j j' hj hj'
    simp only [Matrix.submatrix_apply] at hj hj'
    exact e'.injective (hrow _ _ _ hj hj')
  · intro i i' j hi hi'
    simp only [Matrix.submatrix_apply] at hi hi'
    exact e.injective (hcol _ _ _ hi hi')

end BoundedFreeComplex
