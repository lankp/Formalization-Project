/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.ShamashComplex

/-!
# Reduction of the terms and maps of a complex modulo an element

For modules $U_j$ over a commutative ring `Q` and $f\in Q$, this file defines the modules
$U_j/fU_j$ over $Q/(f)$ and the maps between them which `Q`-linear maps $U_i\to U_j$ induce.  For a
complex `U` with a square-zero homotopy between `f` and `0`, they are the input of the complex of
`ChainComplex.Shamash` over $Q/(f)$.

## Main definitions

* `ChainComplex.Shamash.Reduction`, `ChainComplex.Shamash.reduceMap`: reduction modulo `f`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Example 3.1.2.

## Tags

change of rings, hypersurface, reduction
-/

@[expose] public section

universe u v

namespace ChainComplex.Shamash

variable {Q : Type u} [CommRing Q] (f : Q) (U : ℕ → Type v) [∀ j, AddCommGroup (U j)]
  [∀ j, Module Q (U j)]

/-- The reduction $U_j / f U_j$ of the module $U_j$ modulo `f`, a module over $Q/(f)$.  An
abbreviation, so that the module structure of a quotient applies. -/
abbrev Reduction (j : ℕ) : Type v := U j ⧸ (Ideal.span {f} • (⊤ : Submodule Q (U j)))

variable {f U}

variable (f) in
/-- The reduction modulo `f` of a `Q`-linear map, a $Q/(f)$-linear map. -/
noncomputable def reduceMap {i j : ℕ} (φ : U i →ₗ[Q] U j) :
    Reduction f U i →ₗ[Q ⧸ Ideal.span {f}] Reduction f U j :=
  LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
    (Submodule.mapQ _ _ φ (by
      rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
      exact Submodule.smul_mono le_rfl le_top))

/-- The map $U_i/fU_i\to U_j/fU_j$ induced by a linear map $\varphi\colon U_i\to U_j$ sends the
class of `x` to the class of $\varphi(x)$. -/
@[simp]
theorem reduceMap_mk {i j : ℕ} (φ : U i →ₗ[Q] U j) (x : U i) :
    reduceMap f φ (Submodule.Quotient.mk x) = Submodule.Quotient.mk (φ x) := rfl

end ChainComplex.Shamash
