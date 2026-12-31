/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Defs/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Properties
public import Preliminaries.Tags.StacksAttribute

/-!
# Varieties over a field

Let `k` be a field. A *variety* over `k` is an integral scheme `X` with a separated morphism of
finite type `f : X ⟶ Spec k`. It is *proper* if `f` is proper.

## Main definitions

* `AlgebraicGeometry.IsVariety`: a variety over a field.
* `AlgebraicGeometry.IsProperVariety`: a proper variety over a field.

## Main results

* `AlgebraicGeometry.isProperVariety_iff`: a proper variety is a variety with proper structure
  morphism.

## References

* [Stacks Project, Tag 020D](https://stacks.math.columbia.edu/tag/020D)
* [Stacks Project, Tag 04L1](https://stacks.math.columbia.edu/tag/04L1)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A scheme over a field is a variety if it is integral and its structure morphism is separated
and of finite type. -/
@[stacks 020D, stacks 03RE "the variety clause"]
class IsVariety (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) : Prop
    extends IsIntegral X, IsSeparated f, LocallyOfFiniteType f, QuasiCompact f

add_to_stacks 04L1 "affine_variety_2" AlgebraicGeometry.IsAffine
add_to_ega "I 1.7.1" AlgebraicGeometry.IsAffine

/-- A variety over a field is proper if its structure morphism is proper. -/
@[stacks 04L1 "proper_variety"]
class IsProperVariety (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) : Prop
    extends IsVariety k f, IsProper f

/-- A scheme over a field is a proper variety if and only if it is a variety and its structure
morphism is proper. -/
theorem isProperVariety_iff (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) :
    IsProperVariety k f ↔ IsVariety k f ∧ IsProper f :=
  ⟨fun h ↦ ⟨h.toIsVariety, h.toIsProper⟩,
    fun ⟨_, _⟩ ↦ IsProperVariety.mk⟩

end AlgebraicGeometry

end
