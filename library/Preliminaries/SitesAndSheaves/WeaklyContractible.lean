/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/WeaklyContractible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import Preliminaries.Tags.StacksAttribute

/-!
# Weakly contractible objects, and "enough `P` objects"

In a site `C`:

1. an object `U` is *weakly contractible* if every surjection of sheaves of sets on `C` is
   surjective on sections over `U`; equivalently, for every covering `{U_i → U}` the morphism
   `π^# : ∐ h_{U_i}^# ⟶ h_U^#` admits a section;
2. `C` has *enough weakly contractible objects* if every object has a covering by weakly
   contractible ones;
3. more generally, for a property `P` of objects, `C` has *enough `P` objects* if every
   object has a covering by objects with `P`.

## Main definitions

* `CategoryTheory.GrothendieckTopology.HasEnoughObjects`: a site has enough `P` objects.

## References

* [Stacks Project, Tag 090K](https://stacks.math.columbia.edu/tag/090K)
* [Stacks Project, Tag 090L](https://stacks.math.columbia.edu/tag/090L)
-/

@[expose] public section

open CategoryTheory Limits Opposite

namespace CategoryTheory.GrothendieckTopology

universe v u
variable {C : Type u} [Category.{v} C] [Small.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J (Type v)]

/-- A site `C` *has enough `P` objects*, for a property `P` of objects of `C`, if every object
`U` of `C` has a covering `{U_i → U}` with `P (U_i)` for all `i`. -/
@[stacks 090L "(3)"]
def HasEnoughObjects (P : ObjectProperty C) : Prop :=
  ∀ U : C,
    ∃ (I : Type v) (Ui : I → C) (f : ∀ i, Ui i ⟶ U), Sieve.ofArrows Ui f ∈ J U ∧ ∀ i, P (Ui i)

end CategoryTheory.GrothendieckTopology
