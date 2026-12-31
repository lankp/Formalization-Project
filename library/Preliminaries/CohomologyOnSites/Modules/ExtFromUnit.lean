/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Modules/ExtFromUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsCorepresentable
public import Preliminaries.SitesAndSheaves.GlobalSections.ModuleCohomologyComparisonDef

/-!
# Extensions of the structure sheaf and cohomology

Let `(C, O)` be a ringed site on a small category and `M` a sheaf of `O`-modules. Then
`Ext^n(O, M) ≅ H^n(C, M)` for every `n`.

## Main definitions

* `DCAG.Cohomology.SiteModules.extEquivCohomology`: this isomorphism.

## References

* [Stacks Project, Tag 03F1](https://stacks.math.columbia.edu/tag/03F1), the case `n = 1`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

universe w u

namespace DCAG.Cohomology.SiteModules

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}

/-- The isomorphism `Ext^n(O, M) ≅ H^n(C, M)` of abelian groups for a sheaf of `O`-modules `M`. -/
def extEquivCohomology (R : Sheaf J RingCat.{u}) [HasExt.{w} (SheafOfModules.{u} R)]
    (M : SheafOfModules.{u} R) (n : ℕ) :
    Ext.{w} (SheafOfModules.unit R) M n ≃+ (cohomologyFunctor R n).obj M :=
  letI := HasDerivedCategory.standard (SheafOfModules.{u} R)
  have : HasExt.{u} (SheafOfModules.{u} R) := hasExt_of_enoughInjectives _
  have := preservesFiniteLimits_globalSectionsFunctor_ringUniverse R
  let F := forget₂ (ModuleCat.{u} (RingCat.sectionsSubring R.obj)) AddCommGrpCat.{u}
  (Ext.homAddEquiv.trans Ext.homAddEquiv.symm).trans
    (((ModuleSheafCohomology.extFunctorObjIsoRightDerived (globalSectionsFunctor R ⋙ F) _
      (coyonedaUnitGlobalSectionsIso R).symm n ≪≫
        Functor.rightDerivedCompIso (globalSectionsFunctor R) F n).app M).addCommGroupIsoToAddEquiv)

end DCAG.Cohomology.SiteModules

end
