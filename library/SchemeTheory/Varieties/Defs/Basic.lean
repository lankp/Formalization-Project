/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Defs/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Properties
public import Preliminaries.Tags.StacksAttribute

/-!
# Varieties over a field

Let `k` be a field. A *variety* over `k` is a scheme `X` equipped with a structure morphism
`f : X ⟶ Spec k` such that `X` is integral and `f` is separated and of finite type. A variety
is *proper* or *smooth* when its structure morphism is, and *affine* when its underlying scheme
is.

## Main definitions

* `AlgebraicGeometry.IsVariety`: the property of a structure morphism to the spectrum of a field
  that makes its source a variety.
* `AlgebraicGeometry.IsProperVariety`: a variety whose structure morphism is proper.

## Main results

* `AlgebraicGeometry.isProperVariety_iff` and `AlgebraicGeometry.isSmoothVariety_iff`:
  characterizations of the two classes as a variety together with the corresponding property of
  the structure morphism.

## References

* [Stacks Project, Tag 020D](https://stacks.math.columbia.edu/tag/020D)
* [Stacks Project, Tag 04L1](https://stacks.math.columbia.edu/tag/04L1)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A scheme over a field is a variety when it is integral and its structure morphism is
separated and of finite type. -/
@[stacks 020D, stacks 03RE "the variety clause"]
class IsVariety (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) : Prop
    extends IsIntegral X, IsSeparated f, LocallyOfFiniteType f, QuasiCompact f

add_to_stacks 04L1 "affine_variety_2" AlgebraicGeometry.IsAffine
add_to_ega "I 1.7.1" AlgebraicGeometry.IsAffine

/-- A variety over a field is proper when its structure morphism to the spectrum of the field
is proper. -/
@[stacks 04L1 "proper_variety"]
class IsProperVariety (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) : Prop
    extends IsVariety k f, IsProper f

/-- A proper variety is exactly a variety whose structure morphism is proper. -/
theorem isProperVariety_iff (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) :
    IsProperVariety k f ↔ IsVariety k f ∧ IsProper f :=
  ⟨fun h => ⟨h.toIsVariety, h.toIsProper⟩,
    fun ⟨_, _⟩ => IsProperVariety.mk⟩

end AlgebraicGeometry

end
