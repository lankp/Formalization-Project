/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/WeaklyEtale/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.RingHom.Flat

/-!
# Ring maps with flat multiplication map

## Main definitions

* `Algebra.MulFlat`: the multiplication map `S ⊗[R] S → S` is flat.

## References

* [Stacks Project, Tag 092H](https://stacks.math.columbia.edu/tag/092H)
-/

@[expose] public section

open scoped TensorProduct

namespace Algebra

/-- The multiplication map `S ⊗[R] S → S` is flat; the second of the two conditions of
`Algebra.WeaklyEtale`. -/
abbrev MulFlat (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  (Algebra.TensorProduct.lmul' R (S := S)).Flat

end Algebra
