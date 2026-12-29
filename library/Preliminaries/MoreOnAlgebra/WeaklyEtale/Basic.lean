/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/WeaklyEtale/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Etale.Weakly

@[expose] public section

-- Required by the `ULift` transport steps in `MulFlat.ulift_iff` and
-- `MulFlat.trans`: without it the rewrites there fail on the `ULift.algebra'`
-- instance, which is only reducibly equal to the one inferred.
set_option backward.isDefEq.respectTransparency false

universe u₁ u₂ u₃

/-!
# Base change and composition of weakly étale ring maps

For a commutative `R`-algebra `S`, `Algebra.MulFlat R S` is flatness of the multiplication map
`S ⊗[R] S → S`, the second of the two conditions defining a weakly étale ring map
(`Algebra.WeaklyEtale`). This file shows that flatness of the multiplication map, and weak
étaleness, are stable under base change and under composition.

## Main definitions

* `Algebra.MulFlat`: flatness of the multiplication map `S ⊗[R] S → S`.

## Implementation notes

The base change of `B` along `A → A'` is taken to be `A' ⊗[A] B`, with the base ring on the
left, the form for which Mathlib provides the algebra instances. A composite `A → B → C` is
expressed by `Algebra A B`, `Algebra B C`, `Algebra A C` and `IsScalarTower A B C`.

## References

* [Stacks Project, Tag 092H](https://stacks.math.columbia.edu/tag/092H)
* [Stacks Project, Tag 092J](https://stacks.math.columbia.edu/tag/092J)
-/

open scoped TensorProduct

namespace Algebra

/-- Flatness of the multiplication map (codiagonal) `μ_{S/R} : S ⊗[R] S → S`, i.e.
flatness of `S` as a module over `S ⊗[R] S` via `s₁ ⊗ s₂ ↦ s₁ s₂`. This is the
second of the two conditions defining a weakly étale ring map, the field
`Algebra.WeaklyEtale.flat_lmul'` of `Algebra.WeaklyEtale`. -/
abbrev MulFlat (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  (Algebra.TensorProduct.lmul' R (S := S)).Flat

end Algebra
