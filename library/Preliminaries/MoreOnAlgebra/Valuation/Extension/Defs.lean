/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Valuation/Extension/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Preliminaries.Tags.StacksAttribute

/-!
# Extensions of valuation rings

An extension of valuation rings is an injective local homomorphism between valuation rings.

## Main definitions

* `ValuationRing.IsExtension`: extensions of valuation rings.

## References

* [Stacks Project, Tag 0ASG](https://stacks.math.columbia.edu/tag/0ASG)
-/

@[expose] public section

universe u v w x

open IsLocalRing ValuationRing

namespace ValuationRing

/-- An extension of valuation rings is an injective local ring homomorphism. -/
@[stacks 0ASG "extension of valuation rings"]
def IsExtension {A : Type u} {B : Type v}
    [CommRing A] [IsDomain A] [ValuationRing A]
    [CommRing B] [IsDomain B] [ValuationRing B]
    (f : A →+* B) : Prop :=
  Function.Injective f ∧ IsLocalHom f

end ValuationRing
