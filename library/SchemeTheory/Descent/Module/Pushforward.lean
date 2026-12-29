/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Module/Pushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.Module.DescentData
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Pushforward of module descent data

For a commutative ring map `R → A`, the pushforward of a module descent datum is the
`R`-module of sections of its underlying `A`-module on which the two canonical pullbacks
to `A ⊗[R] A` agree.

## Main definitions

* `ModuleCat.pushforward` is the functor from module descent data to `R`-modules.
* `ModuleCat.invariantSubmodule` is the submodule of invariant sections it is built from.

## Implementation notes

The object part is implemented as the submodule cut out by
`θ (m ⊗ 1) = 1 ⊗ m`.  Thus its subtype inclusion is the equalizer arrow in the source.
The morphism part is restriction of the underlying map of descent data; compatibility with
the transition maps makes this restriction well-defined.  The functor is marked
`implicit_reducible` so that dependent uses of its object and map projections compute.

## References

* [Stacks Project, Tag 08X5](https://stacks.math.columbia.edu/tag/08X5)
-/

@[expose] public section

universe u v w

noncomputable section

namespace ModuleCat

open CategoryTheory TensorProduct

variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]

/-- The `R`-submodule of invariant sections of a module descent datum. -/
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

end
