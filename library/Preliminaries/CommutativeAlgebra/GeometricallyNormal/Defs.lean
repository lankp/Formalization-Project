/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyNormal/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Geometrically normal algebras

## Main definitions

* `Algebra.IsGeometricallyNormal`: an algebra `A` over a field `k` is *geometrically normal* if
  `k' ⊗[k] A` is a normal ring for every field extension `k'/k`.

## Implementation notes

The definition is the first of the four equivalent conditions of
`Algebra.isNormalRing_tensorProduct_tfae`. The field `k'` lies in the universe of `k`;
`Algebra.IsGeometricallyNormal.isNormalRing_tensorProduct_of_field` treats all universes.

## References

* [Stacks 0380](https://stacks.math.columbia.edu/tag/0380), Definition 10.166.2, in the section
  "Geometrically normal algebras"; a normal ring is Definition 00GV, and the four equivalent
  conditions the definition refers to are Lemma 037Z.
-/

@[expose] public section

universe u v

open scoped TensorProduct

namespace Algebra

/-- An algebra `A` over a field `k` is *geometrically normal* if `k' ⊗[k] A` is a normal ring for
every field extension `k'/k`. -/
@[stacks 0380, ega "IV 6.7.6"]
class IsGeometricallyNormal (k : Type u) (A : Type v) [Field k] [CommRing A]
    [Algebra k A] : Prop where
  /-- The base change of `A` to every field extension of `k` is a normal ring. -/
  isNormalRing_tensorProduct (k' : Type u) [Field k'] [Algebra k k'] : IsNormalRing (k' ⊗[k] A)

end Algebra
