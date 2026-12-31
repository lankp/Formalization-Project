/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionsExact/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Taking sections of a sheaf over an object is left exact

## Main results

* `preservesFiniteLimits_sheafSections_obj`: sections of sheaves over an object preserve finite
  limits.
* `preservesFiniteLimits_secF`: so do sections over an open subset of sheaves of modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe v₁ u₁ v₂ u₂ u₃

namespace DCAG.SectionsExact

section SheafSections

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  (A : Type u₂) [Category.{v₂} A] [HasFiniteLimits A]

/-- **Taking sections over an object is left exact.** The functor
`(sheafSections J A).obj K : Sheaf J A ⥤ A` preserves finite limits. -/
@[sga "4 II 4.1" "Clause 3"]
instance preservesFiniteLimits_sheafSections_obj (K : Cᵒᵖ) :
    PreservesFiniteLimits ((sheafSections J A).obj K) :=
  inferInstanceAs <| PreservesFiniteLimits (sheafToPresheaf J A ⋙ (evaluation Cᵒᵖ A).obj K)

end SheafSections

section Sections

variable {X : Type u₁} [TopologicalSpace X]
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u₂})

/-- **The global-sections functor `Γ(U, -)` on sheaves of `𝒪_X`-modules is left exact.** -/
@[sga "4½ Arcata 1.6.5" "special case"]
instance preservesFiniteLimits_secF (U : Opens X) :
    PreservesFiniteLimits (secF.{u₁, u₂, u₃} R U) :=
  comp_preservesFiniteLimits _ _

end Sections

end DCAG.SectionsExact
