/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/UniversallyInjective/Exactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Preliminaries.Tags.StacksAttribute

/-!
# Exact functors that reflect zero objects

## Main results

* `CategoryTheory.Functor.reflectsMonomorphisms_of_preservesFiniteLimits_of_reflectsZeroObjects`: a
  left exact functor between abelian categories that reflects zero objects reflects monomorphisms.
* `CategoryTheory.Functor.reflectsEpimorphisms_of_preservesFiniteColimits_of_reflectsZeroObjects`: a
  right exact one reflects epimorphisms.

The tagged instance of Mathlib is also [EGA, 0 20.6.21].

## References

* [Stacks Project, Tag 08WK](https://stacks.math.columbia.edu/tag/08WK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂ u

add_to_stacks 08WK "exactness of extension of scalars"
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat

namespace CategoryTheory.Functor

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B]

/-- A left exact functor between abelian categories that reflects zero objects reflects
monomorphisms. -/
@[stacks 08WK "monomorphisms"]
theorem reflectsMonomorphisms_of_preservesFiniteLimits_of_reflectsZeroObjects
    (F : A ⥤ B) [PreservesFiniteLimits F]
    (hF : ∀ X, IsZero (F.obj X) → IsZero X) : F.ReflectsMonomorphisms :=
  ⟨fun f hf ↦ (Preadditive.mono_iff_isZero_kernel f).mpr <| hF _ <|
    ((Preadditive.mono_iff_isZero_kernel (F.map f)).mp hf).of_iso (PreservesKernel.iso F f)⟩

/-- A right exact functor between abelian categories that reflects zero objects reflects
epimorphisms. -/
@[stacks 08WK "epimorphisms"]
theorem reflectsEpimorphisms_of_preservesFiniteColimits_of_reflectsZeroObjects
    (F : A ⥤ B) [PreservesFiniteColimits F]
    (hF : ∀ X, IsZero (F.obj X) → IsZero X) : F.ReflectsEpimorphisms :=
  ⟨fun f hf ↦ (Preadditive.epi_iff_isZero_cokernel f).mpr <| hF _ <|
    ((Preadditive.epi_iff_isZero_cokernel (F.map f)).mp hf).of_iso (PreservesCokernel.iso F f)⟩

end CategoryTheory.Functor
