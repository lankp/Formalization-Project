/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/Extensions/FirstCohomologyAndExtensions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.Order.CompletePartialOrder
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.ShortComplex.MapHomologyPi
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification

/-!
# Cohomology of a ringed space and of its site of opens

Let `(X, O_X)` be a ringed space, given by a sheaf of rings on the opens of `X`.

## Main definitions

* `DCAG.Cohomology.SpaceModules.globalSectionsIsoSectionsTop`: the global sections of a sheaf of
  modules on the site of opens are its sections over `X`.
* `DCAG.Cohomology.SpaceModules.cohomologyIsoSiteCohomology`: the cohomology `H^n(X, -)` of the
  space is the cohomology of the site of opens, as an abelian group.

## References

* [Stacks Project, Tag 0B3A](https://stacks.math.columbia.edu/tag/0B3A)
* [Stacks Project, Tag 071H](https://stacks.math.columbia.edu/tag/071H)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace DCAG.Cohomology.SpaceModules

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] HasExt.standard

variable {X : Type u} [TopologicalSpace X]
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- The forgetful functor from modules over the ring `Γ(X, O_X)` of global sections to abelian
groups. It is reducible since it only abbreviates `forget₂`. -/
abbrev forgetGlobalSectionsModule :
    ModuleCat.{u} (RingCat.sectionsSubring R.obj) ⥤ AddCommGrpCat.{u} :=
  forget₂ _ _

/-- The compatible families of sections of a sheaf of modules over all opens of `X` are the sections
over `X`. -/
def globalSectionsIsoSectionsTop :
    SiteModules.globalSectionsFunctor R ⋙ forgetGlobalSectionsModule R ≅ secF R ⊤ :=
  NatIso.ofComponents (fun M ↦ (AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun s : M.sections ↦ s.eval (op ⊤)) (fun _ _ ↦ rfl))
    ⟨fun s t h ↦ by
      apply Subtype.ext
      funext U
      have hs := M.val.sections_property s (homOfLE (le_top : U.unop ≤ ⊤)).op
      have ht := M.val.sections_property t (homOfLE (le_top : U.unop ≤ ⊤)).op
      exact hs.symm.trans ((congrArg (M.val.map _) h).trans ht),
     fun x ↦ ⟨M.val.sectionsMk (fun U ↦ M.val.map (homOfLE (le_top : U.unop ≤ ⊤)).op x)
        (by
          intro U V i
          rw [← M.val.map_comp_apply]
          congr 2), by
        change M.val.map (homOfLE (le_top : (⊤ : Opens X) ≤ ⊤)).op x = x
        change M.val.map (𝟙 (op (⊤ : Opens X))) x = x
        exact congrArg (fun f ↦ f x) (M.val.map_id _)⟩⟩).toAddCommGrpIso)
    (by intro M N f; ext s; rfl)

/-- The cohomology `H^n(X, -)` of a ringed space is the cohomology of the site of its opens
([Stacks, Tag 071H]), as an abelian group. -/
def cohomologyIsoSiteCohomology (n : ℕ) :
    SiteModules.cohomologyFunctor R n ⋙ forgetGlobalSectionsModule R ≅ Hfunctor R ⊤ n :=
  ModuleComparison.rightDerivedCompIso _ _ _ (globalSectionsIsoSectionsTop R) n

end DCAG.Cohomology.SpaceModules

end
