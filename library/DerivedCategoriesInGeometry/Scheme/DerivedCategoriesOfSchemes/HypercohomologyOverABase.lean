/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedAcyclic/HypercohomologyOverABase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.GlobalSectionsOverABase
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace

/-!
# Global sections over a base ring

Let `X` be a scheme over a commutative ring `A`.  The global sections of an `𝒪_X`-module are an
`A`-module.

## Main definitions

* `AlgebraicGeometry.baseSections`: the functor of global sections to `A`-modules.
* `AlgebraicGeometry.homotopyBaseSections`: the induced functor from the homotopy category to
  `D(A)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))

/-- The global sections of an `𝒪_X`-module as an `A`-module. -/
abbrev baseSections : SheafOfModules.{u} (structureSheafRing X.toRingedSpace) ⥤
    ModuleCat.{u} A :=
  SheafOfModules.evaluation (structureSheafRing X.toRingedSpace) (op (⊤ : Opens X.carrier)) ⋙
    restrictScalarsOver f

/-- The functor `K(𝒪_X) ⥤ D(A)` induced by global sections. -/
abbrev homotopyBaseSections :
    HomotopyCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
      (ComplexShape.up ℤ) ⥤ DerivedCategory (ModuleCat.{u} A) :=
  (baseSections f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

end AlgebraicGeometry

end
