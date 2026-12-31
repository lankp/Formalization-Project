/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AlternatingCech/KoszulResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules and docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Preliminaries.CommutativeAlgebra.ExteriorPower.Koszul
public import Preliminaries.MoreOnAlgebra.Spaces.AlternatingCech.ExteriorPower

/-!
# The Koszul complex of a linear form with value one is exact

Let `d` be a linear form on an `R`-module `M`. If `d e = 1` for some `e`, then left multiplication
by `e` is a contracting homotopy of the Koszul complex `⋯ ⟶ ⋀²M ⟶ M ⟶ R` of `d`.

## Main results

* `exteriorPower.contract_wedgeLeft_add_wedgeLeft_contract`: `d(e ∧ x) + e ∧ d(x) = d(e) x`.
* `exteriorPower.contract_exact_of_apply_eq_one`: the Koszul complex is exact in positive degrees.

## References

* [Stacks Project, Tag 0626](https://stacks.math.columbia.edu/tag/0626)
-/

public section

open CliffordAlgebra ExteriorAlgebra

namespace exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Contraction by `d` and left multiplication by `e` satisfy `d(e ∧ x) + e ∧ d(x) = d(e) x` on the
exterior powers. -/
theorem contract_wedgeLeft_add_wedgeLeft_contract (d : Module.Dual R M) (e : M) (n : ℕ)
    (x : ⋀[R]^(n + 1) M) :
    contract d (n + 1) (wedgeLeft e (n + 1) x) + wedgeLeft e n (contract d n x) = d e • x := by
  refine Subtype.ext ?_
  push_cast [Submodule.coe_add, coe_contract, coe_wedgeLeft, SetLike.val_smul]
  rw [contractLeft_ι_mul]
  abel

/-- The Koszul complex of a linear form `d` with `d e = 1` is exact in positive degrees. -/
theorem contract_exact_of_apply_eq_one (d : Module.Dual R M) {e : M} (he : d e = 1) (n : ℕ) :
    Function.Exact (contract d (n + 1)) (contract d n) := by
  intro y
  refine ⟨fun hy ↦ ⟨wedgeLeft e (n + 1) y, ?_⟩, ?_⟩
  · have h := contract_wedgeLeft_add_wedgeLeft_contract d e n y
    rwa [hy, map_zero, add_zero, he, one_smul] at h
  · rintro ⟨z, rfl⟩
    exact contract_contract d n z

end exteriorPower

end
