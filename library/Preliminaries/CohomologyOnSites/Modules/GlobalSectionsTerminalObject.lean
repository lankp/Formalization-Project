/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Modules/GlobalSectionsTerminalObject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsInitialForget

/-!
# The functor of global sections on a site with a terminal object

Let `O` be a sheaf of rings on a site `C` and `V` a terminal object of `C`. As functors to modules
over `Γ(C, O)`, the global sections are the sections over `V`, with scalars restricted along
`Γ(C, O) ⟶ O(V)`.

## Main definitions

* `DCAG.Cohomology.SiteModules.globalSectionsEvalLinear`: the value of a global section at an
  object, as a linear map.
* `DCAG.Cohomology.SiteModules.globalSectionsIsoEvaluation`: the isomorphism of functors for a
  terminal object.

## Main results

* `DCAG.Cohomology.SiteModules.bijective_globalSectionsEval`: the value at a terminal object
  determines a global section and is arbitrary.

## References

* [Stacks Project, Tag 071H](https://stacks.math.columbia.edu/tag/071H)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.Cohomology.SiteModules

universe u v r w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (O : Sheaf J RingCat.{r})

/-- The value of a global section at an object `V`, as a map of modules over `Γ(C, O)`. The sections
over `V` are lifted to the universe of the global sections. -/
def globalSectionsEvalLinear (V : C) (M : SheafOfModules.{w} O) :
    (globalSectionsFunctor.{u, v, r, w} O).obj M ⟶
      (ModuleCat.uliftFunctor.{max u w}
          (RingCat.sectionsSubring O.obj)).obj
        ((ModuleCat.restrictScalars (globalSectionEval O (op V))).obj
          ((SheafOfModules.evaluation O (op V)).obj M)) :=
  ModuleCat.ofHom
    { toFun := fun s ↦ ULift.up (s.eval (op V))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- The map `globalSectionsEvalLinear` on a global section. -/
@[simp]
theorem globalSectionsEvalLinear_apply (V : C) (M : SheafOfModules.{w} O) (s : M.sections) :
    (globalSectionsEvalLinear O V M).hom s = ULift.up (s.eval (op V)) :=
  rfl

variable {V : C}

/-- If `V` is a terminal object, then `globalSectionsEvalLinear` is bijective. -/
theorem bijective_globalSectionsEval (hV : IsTerminal V) (M : SheafOfModules.{w} O) :
    Function.Bijective (globalSectionsEvalLinear O V M).hom :=
  ((globalSectionsEquivOfIsInitial O M (op V) (initialOpOfTerminal hV)).trans
    Equiv.ulift.symm).bijective

/-- If `V` is a terminal object, then the functor of global sections is that of the sections over
`V`, as modules over `Γ(C, O)` and up to the universe. -/
def globalSectionsIsoEvaluation (hV : IsTerminal V) :
    globalSectionsFunctor.{u, v, r, w} O ≅
      SheafOfModules.evaluation O (op V) ⋙
        ModuleCat.restrictScalars (globalSectionEval O (op V)) ⋙
        ModuleCat.uliftFunctor.{max u w} (RingCat.sectionsSubring O.obj) :=
  NatIso.ofComponents
    (fun M ↦ (LinearEquiv.ofBijective (globalSectionsEvalLinear O V M).hom
      (bijective_globalSectionsEval O hV M)).toModuleIso)
    (fun _ ↦ rfl)

end DCAG.Cohomology.SiteModules

end
