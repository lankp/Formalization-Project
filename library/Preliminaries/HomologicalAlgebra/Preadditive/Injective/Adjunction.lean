/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Preadditive/Injective/Adjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Preliminaries.Tags.StacksAttribute

/-!
# Injective objects and adjoint functors

## Main results

* `preservesInjectiveObjects_of_isExact`: a functor with an exact left adjoint preserves injective
  objects.

## References

* [Stacks Project, Tag 0160](https://stacks.math.columbia.edu/tag/0160)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]

/-- An exact functor `v` preserves monomorphisms. -/
theorem preservesMonomorphisms_of_isExact
    (u : A ⥤ B) (v : B ⥤ A) [u.Additive] [v.Additive]
    (hv : (PreservesFiniteLimits v ∧ PreservesFiniteColimits v)) :
    v.PreservesMonomorphisms :=
  have : PreservesFiniteLimits v := hv.1
  preservesMonomorphisms_of_preservesLimitsOfShape v

/-- A functor `u` with an exact left adjoint `v` preserves injective objects. -/
@[sga "4 V 0.2", sga "4½ Arcata 2.3.3" "more general"]
theorem preservesInjectiveObjects_of_isExact
    (u : A ⥤ B) (v : B ⥤ A) [u.Additive] [v.Additive]
    (adj : v ⊣ u) (hv : (PreservesFiniteLimits v ∧ PreservesFiniteColimits v)) :
    u.PreservesInjectiveObjects :=
  have := preservesMonomorphisms_of_isExact u v hv
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj

add_to_stacks 0160 "for a left adjoint that reflects monomorphisms"
  CategoryTheory.EnoughInjectives.of_adjunction
add_to_sga "4 V 0.2" "2)" CategoryTheory.EnoughInjectives.of_adjunction
