/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/AssociatedSheaf/FreeMatrix.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.AssociatedSheaf.Free

/-!
# Global sections of free sheaves of modules

Let `(X, 𝒪_X)` be a ringed space and `α : R → Γ(X, 𝒪_X)` a homomorphism of rings.

## Main definitions

* `DCAG.AssociatedSheaf.unitTop`, `DCAG.AssociatedSheaf.freeUnitTop`: the section `1` of `𝒪_X`, and
  that of the `i`-th summand of a free sheaf of modules.
* `DCAG.AssociatedSheaf.smulTop`: the action of `Γ(X, 𝒪_X)` on global sections.

## Main results

* `DCAG.AssociatedSheaf.smul_globalSections`: an element of `R` acts on global sections through `α`.

## Implementation notes

The definitions are abbreviations: they fix the type of a global section, so that instance search
finds the action.

## References

* [Stacks Project, Tag 01BH](https://stacks.math.columbia.edu/tag/01BH)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace DCAG.AssociatedSheaf

universe w v₁ u₁ u

attribute [local instance] hasModuleSheafify moduleSheafifyWEqualsLocallyBijective
  isLeftAdjoint_associatedSheafFunctor

variable (X : RingedSpace.{u, u})

/-- The global section `1` of the structure sheaf, as a sheaf of modules. -/
abbrev unitTop : (SheafOfModules.unit (structureSheafRing X)).val.obj (op ⊤) :=
  (1 : (structureSheafRing X).obj.obj (op ⊤))

/-- The global section `1` of the `i`-th summand of the free sheaf of modules on `I`. -/
abbrev freeUnitTop {I : Type u} (i : I) :
    (SheafOfModules.free (R := structureSheafRing X) I).val.obj (op ⊤) :=
  (SheafOfModules.ιFree (R := structureSheafRing X) i).val.app (op ⊤)
    (unitTop X)

/-- The action of a global section of the structure sheaf on a global section of `Y`. -/
abbrev smulTop (Y : SheafOfModules.{u} (structureSheafRing X))
    (ρ : (structureSheafRing X).obj.obj (op ⊤)) (y : Y.val.obj (op ⊤)) :
    Y.val.obj (op ⊤) := ρ • y

variable {R : Type u} [CommRing R] (α : R →+* X.presheaf.obj (op ⊤))

/-- An element of `R` acts on the global sections of `Y` through `α`. -/
lemma smul_globalSections (Y : SheafOfModules.{u} (structureSheafRing X))
    (r : R) (y : (globalSectionsFunctor.{u, u} X α).obj Y) :
    (r • y : (globalSectionsFunctor.{u, u} X α).obj Y) = smulTop X Y (α r) y :=
  congrArg (fun s : (structureSheafRing X).obj.obj (op ⊤) ↦ smulTop X Y s y)
    (globalSectionsMap_app_top_apply X α r)

end DCAG.AssociatedSheaf
