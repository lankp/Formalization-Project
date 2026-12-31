/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/WeaklyContractible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Sites with enough objects of a property

## Main definitions

* `CategoryTheory.GrothendieckTopology.HasEnoughObjects`: every object has a covering by a family of
  objects with a property `P`, as in [Stacks, Tag 090L], (3).

## References

* [Stacks Project, Tag 090L](https://stacks.math.columbia.edu/tag/090L)
-/

@[expose] public section

open CategoryTheory Limits Opposite

namespace CategoryTheory.GrothendieckTopology

universe v u
variable {C : Type u} [Category.{v} C] [Small.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J (Type v)]

/-- A site has enough objects with the property `P` if every object `U` has a covering `{U i ⟶ U}`
such that every `U i` has the property `P`. -/
@[stacks 090L "(3)"]
def HasEnoughObjects (P : ObjectProperty C) : Prop :=
  ∀ U : C,
    ∃ (I : Type v) (Ui : I → C) (f : ∀ i, Ui i ⟶ U), Sieve.ofArrows Ui f ∈ J U ∧ ∀ i, P (Ui i)

end CategoryTheory.GrothendieckTopology
