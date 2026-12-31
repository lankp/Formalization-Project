/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Modules/GlobalSectionsCorepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The sheaf of rings represents the global sections

Let `O` be a sheaf of rings on a site `C`. The global sections of a sheaf of `O`-modules `M` are the
morphisms `O ⟶ M`. So the functor of global sections is left exact. The modules are in the universe
of the rings; those of the site are arbitrary.

## Main definitions

* `DCAG.Cohomology.SiteModules.unitSectionsAddEquiv`: the isomorphism `Hom(O, M) ≃+ Γ(C, M)`.
* `DCAG.Cohomology.SiteModules.coyonedaUnitGlobalSectionsIso`: the same as an isomorphism of
  functors.

## Main results

* `DCAG.Cohomology.SiteModules.preservesFiniteLimits_globalSectionsFunctor_ringUniverse`: the
  functor of global sections is left exact.

## References

* [Stacks Project, Tag 071H](https://stacks.math.columbia.edu/tag/071H)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v r

namespace DCAG.Cohomology.SiteModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The isomorphism between the morphisms `O ⟶ M` and the global sections of `M`. -/
def unitSectionsAddEquiv (R : Sheaf J RingCat.{r}) (M : SheafOfModules.{r} R) :
    (SheafOfModules.unit R ⟶ M) ≃+ M.sections where
  toEquiv := M.unitHomEquiv
  map_add' _ _ := Subtype.ext (funext fun _ ↦ rfl)

/-- The sheaf of rings represents the functor of global sections, with values in abelian groups. -/
def coyonedaUnitGlobalSectionsIso (R : Sheaf J RingCat.{r}) :
    preadditiveCoyoneda.obj (op (SheafOfModules.unit R)) ≅
      globalSectionsFunctor.{u, v, r, r} R ⋙
        forget₂ (ModuleCat.{max u r} (RingCat.sectionsSubring R.obj))
          AddCommGrpCat.{max u r} :=
  NatIso.ofComponents (fun M ↦ (unitSectionsAddEquiv R M).toAddCommGrpIso) (fun f ↦ by
    ext g
    exact SheafOfModules.unitHomEquiv_comp_apply g f)

/-- The functor of global sections of sheaves of modules is left exact. -/
@[sga "4½ Arcata 1.6.5" "more general"]
theorem preservesFiniteLimits_globalSectionsFunctor_ringUniverse (R : Sheaf J RingCat.{r}) :
    PreservesFiniteLimits (globalSectionsFunctor.{u, v, r, r} R) := by
  have h : PreservesFiniteLimits (globalSectionsFunctor.{u, v, r, r} R ⋙
      forget₂ (ModuleCat.{max u r} (RingCat.sectionsSubring R.obj))
        AddCommGrpCat.{max u r}) :=
    preservesFiniteLimits_of_natIso (coyonedaUnitGlobalSectionsIso R)
  exact preservesFiniteLimits_of_reflects_of_preserves _
    (forget₂ (ModuleCat.{max u r} (RingCat.sectionsSubring R.obj)) AddCommGrpCat.{max u r})

end DCAG.Cohomology.SiteModules

end
