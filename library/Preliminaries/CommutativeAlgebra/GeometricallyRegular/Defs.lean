/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyRegular/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Geometrically regular algebras

## Main definitions

* `Algebra.IsGeometricallyRegular`: an algebra `R` over a field `k` is *geometrically regular* if
  `K ⊗[k] R` is a regular ring for every finitely generated field extension `K/k`.

## Implementation notes

A finitely generated field extension is `Algebra.EssFiniteType k K`.  By
`Algebra.forall_isRegularRing_tensorProduct_essFiniteType_iff_finite_isPurelyInseparable` the finite
purely inseparable extensions suffice. The ring `R` is Noetherian, by the case `K = k`. The field
`K` lies in the universe of `k`;
`Algebra.isRegularRing_tensorProduct_of_isGeometricallyRegular` treats all universes.

## References

* [Stacks Project, Tag 0382](https://stacks.math.columbia.edu/tag/0382)
* [Stacks Project, Tag 0381](https://stacks.math.columbia.edu/tag/0381)
* [Stacks Project, Tag 00OD](https://stacks.math.columbia.edu/tag/00OD)
-/

@[expose] public section

universe u v

open TensorProduct

namespace Algebra

/-- A `k`-algebra `R` over a field `k` is *geometrically regular over `k`* if `K ⊗[k] R` is a
regular ring (Definition 00OD) for every finitely generated field extension `K/k`. By Lemma 0381
it is enough to require this for the finite purely inseparable extensions `k'/k`. -/
@[stacks 0382, ega "IV 6.7.6"]
class IsGeometricallyRegular (k : Type u) (R : Type v) [Field k] [CommRing R]
    [Algebra k R] : Prop where
  /-- For every finitely generated field extension `K/k`, the ring `K ⊗[k] R` is regular. -/
  isRegularRing_tensorProduct (K : Type u) [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] : IsRegularRing (K ⊗[k] R)

attribute [instance] IsGeometricallyRegular.isRegularRing_tensorProduct

end Algebra
