/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Valuation/Extension/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Preliminaries.CommutativeAlgebra.Matrix.CommSemiring

/-!
# Extensions of valuation rings

An extension of valuation rings is an injective local homomorphism between valuation rings. It
induces a homomorphism on value groups and an extension of residue fields. The extension is
weakly unramified when the induced homomorphism of value groups is bijective, and its residue
degree is the degree of the induced residue-field extension.

## Main definitions

* `ValuationRing.IsExtension`: an injective local homomorphism of valuation rings.

## References

* [Stacks, Tag 0ASG](https://stacks.math.columbia.edu/tag/0ASG)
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
