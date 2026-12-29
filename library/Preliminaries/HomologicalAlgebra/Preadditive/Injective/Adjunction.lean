/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Preadditive/Injective/Adjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Preliminaries.Tags.StacksAttribute


/-!
# Injectives and adjoint functors

A functor with an exact left adjoint preserves injectives; if the left adjoint of an adjunction
preserves monomorphisms and reflects zero objects, functorial injective embeddings transfer from
the target of the left adjoint to its source; a partially defined adjoint extends to a left
adjoint. The transfer of enough injectives along such an adjunction is
`CategoryTheory.EnoughInjectives.of_adjunction`.
-/

@[expose] public section

section

/-!
## A functor with an exact left adjoint preserves injectives

Let `𝒜` and `𝓑` be abelian categories and let `u : 𝒜 ⥤ 𝓑`, `v : 𝓑 ⥤ 𝒜` be
additive functors with `v ⊣ u`. We compare the conditions

* (a) `v` preserves monomorphisms,
* (b) `v` is exact (preserves finite limits and colimits),
* (c) `u` preserves injective objects.

Then (a) ⇔ (b) ⇒ (c). If `𝒜` has enough injectives, all three are equivalent.
-/

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]

/-- (b) ⇒ (a): If `v` is exact, then `v` preserves monomorphisms. -/
theorem preservesMonomorphisms_of_isExact
    (u : A ⥤ B) (v : B ⥤ A) [u.Additive] [v.Additive]
    (hv : (PreservesFiniteLimits v ∧ PreservesFiniteColimits v)) :
    v.PreservesMonomorphisms :=
  have : PreservesFiniteLimits v := hv.1
  preservesMonomorphisms_of_preservesLimitsOfShape v

/-- (b) ⇒ (c): If `v` is exact, then its right adjoint `u` preserves injective
objects. -/
@[sga "4 V 0.2", sga "4½ Arcata 2.3.3" "more general"]
theorem preservesInjectiveObjects_of_isExact
    (u : A ⥤ B) (v : B ⥤ A) [u.Additive] [v.Additive]
    (adj : v ⊣ u) (hv : (PreservesFiniteLimits v ∧ PreservesFiniteColimits v)) :
    u.PreservesInjectiveObjects :=
  have := preservesMonomorphisms_of_isExact u v hv
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj

end

add_to_stacks 0160 "under v.ReflectsMonomorphisms" CategoryTheory.EnoughInjectives.of_adjunction
add_to_sga "4 V 0.2" "2)" CategoryTheory.EnoughInjectives.of_adjunction
