/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Module/Pushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.Descent.Module.DescentData

/-!
# The invariants of a descent datum

## Main definitions

* `ModuleCat.invariantSubmodule`: the `R`-submodule of the elements `m` of a descent datum with
  `φ (m ⊗ 1) = 1 ⊗ m`.

## References

* [Stacks Project, Tag 08X5](https://stacks.math.columbia.edu/tag/08X5)
-/

@[expose] public section

universe u v w

noncomputable section

namespace ModuleCat

open CategoryTheory TensorProduct

variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]

/-- The `R`-submodule of invariants of a descent datum: the elements `m` with
`φ (m ⊗ 1) = 1 ⊗ m`. -/
@[sga "1 VIII 1.6" "invariant submodule N"]
def invariantSubmodule (D : DescentData.{u, v, w} R A) :
    Submodule R (restrictModule R A D.module) where
  carrier := {m | D.transitionRestrictScalars R A (m ⊗ₜ[R] (1 : A)) =
    (1 : A) ⊗ₜ[R] m}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [add_tmul, map_add, tmul_add, hx, hy]
  smul_mem' r x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [← smul_tmul', map_smul, hx, tmul_smul]

end ModuleCat
