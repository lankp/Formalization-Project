/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedAcyclic/GlobalSectionsOverABase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import SchemeTheory.CohomologyOfSchemes.DerivedSections

/-!
# Restriction of scalars from global functions to a base ring

Let `X` be a scheme over a commutative ring `A`.  Restriction of scalars along `A ⟶ Γ(X, 𝒪_X)` is
an exact functor.

## Main definitions

* `AlgebraicGeometry.restrictScalarsOver`: this functor.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology (sectionsFunctor)

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))

/-- Restriction of scalars along `A ≅ Γ(Spec A, 𝒪) ⟶ Γ(X, 𝒪_X)`. -/
abbrev restrictScalarsOver : ModuleCat.{u} Γ(X, ⊤) ⥤ ModuleCat.{u} A :=
  ModuleCat.restrictScalars (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ f.appTop).hom)

/-- Restriction of scalars to `A` preserves finite limits. -/
instance preservesFiniteLimits_restrictScalarsOver :
    PreservesFiniteLimits (restrictScalarsOver f) :=
  ⟨fun _ _ _ ↦ ⟨fun {_} ↦ inferInstance⟩⟩

/-- Restriction of scalars to `A` preserves finite colimits. -/
instance preservesFiniteColimits_restrictScalarsOver :
    PreservesFiniteColimits (restrictScalarsOver f) :=
  ⟨fun _ _ _ ↦ ⟨fun {_} ↦ inferInstance⟩⟩

end AlgebraicGeometry

end
