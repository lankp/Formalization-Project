/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GenericPointSheaf/ProductSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Sections of a product of sheaves of modules

## Main definitions

* `DCAG.AlgebraicGeometry.GenericPointSheaf.sectionsFunctor`: the sections of `𝒪_X`-modules over an
  open, as a functor.
* `DCAG.AlgebraicGeometry.GenericPointSheaf.productSectionsIso`: the sections of a product are the
  product of the sections.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.GenericPointSheaf

/-- Evaluation of an `𝒪_X`-module on an open set, as a functor into modules over the ring of
sections on that open set. -/
noncomputable abbrev sectionsFunctor (X : Scheme.{u}) (U : X.Opens) :
    X.Modules ⥤ ModuleCat.{u} (X.ringCatSheaf.obj.obj (Opposite.op U)) :=
  SheafOfModules.evaluation X.ringCatSheaf (Opposite.op U)

variable {X : Scheme.{u}} {ι : Type u}

/-- Evaluation on an open set preserves products of `𝒪_X`-modules. -/
noncomputable instance sectionsPreservesLimitsOfShape (U : X.Opens) :
    PreservesLimitsOfShape (Discrete ι) (sectionsFunctor X U) :=
  SheafOfModules.evaluationPreservesLimitsOfShape (Discrete ι) X.ringCatSheaf (Opposite.op U)

/-- The sections of a product of `𝒪_X`-modules over an open set are the product of the
sections of the factors. -/
noncomputable def productSectionsIso (F : ι → X.Modules) (U : X.Opens) :
    (sectionsFunctor X U).obj (∏ᶜ F) ≅ ∏ᶜ fun i ↦ (sectionsFunctor X U).obj (F i) :=
  PreservesProduct.iso _ F

end DCAG.AlgebraicGeometry.GenericPointSheaf
