/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/UniversallyInjective/Exactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Preliminaries.Tags.StacksAttribute

/-!
# Exact functors reflecting zero objects

An exact functor between abelian categories which sends no nonzero object to a zero object
reflects monomorphisms and epimorphisms. Faithfully flat extension of scalars is such a
functor.

## Main results

* `CategoryTheory.Functor.reflectsMonomorphisms_of_preservesFiniteLimits_of_reflectsZeroObjects`
  says that left exactness and reflection of zero objects suffice to reflect monomorphisms.
* `CategoryTheory.Functor.reflectsEpimorphisms_of_preservesFiniteColimits_of_reflectsZeroObjects`
  is the dual statement for epimorphisms.

## Implementation notes

The hypothesis that nonzero objects remain nonzero is expressed as reflection of zero objects.
The two halves of exactness are separated: only preservation of finite limits is needed for
monomorphisms, and only preservation of finite colimits for epimorphisms. Exactness of
extension of scalars is represented by `ModuleCat.preservesFiniteLimits_extendScalars_of_flat`,
registered below, together with its automatic preservation of finite colimits as a left
adjoint.

## References

* [Stacks Project, Tag 08WK](https://stacks.math.columbia.edu/tag/08WK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂ u

add_to_stacks 08WK "exactness of extension of scalars"
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat
add_to_ega "0 20.6.21" "partial" ModuleCat.preservesFiniteLimits_extendScalars_of_flat

namespace CategoryTheory.Functor

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B]

/-- A left exact functor between abelian categories which reflects zero objects reflects
monomorphisms. -/
@[stacks 08WK "monomorphisms"]
theorem reflectsMonomorphisms_of_preservesFiniteLimits_of_reflectsZeroObjects
    (F : A ⥤ B) [PreservesFiniteLimits F]
    (hF : ∀ X, IsZero (F.obj X) → IsZero X) : F.ReflectsMonomorphisms :=
  ⟨fun f hf => (Preadditive.mono_iff_isZero_kernel f).mpr <| hF _ <|
    ((Preadditive.mono_iff_isZero_kernel (F.map f)).mp hf).of_iso (PreservesKernel.iso F f)⟩

/-- A right exact functor between abelian categories which reflects zero objects reflects
epimorphisms. -/
@[stacks 08WK "epimorphisms"]
theorem reflectsEpimorphisms_of_preservesFiniteColimits_of_reflectsZeroObjects
    (F : A ⥤ B) [PreservesFiniteColimits F]
    (hF : ∀ X, IsZero (F.obj X) → IsZero X) : F.ReflectsEpimorphisms :=
  ⟨fun f hf => (Preadditive.epi_iff_isZero_cokernel f).mpr <| hF _ <|
    ((Preadditive.epi_iff_isZero_cokernel (F.map f)).mp hf).of_iso (PreservesCokernel.iso F f)⟩

end CategoryTheory.Functor
