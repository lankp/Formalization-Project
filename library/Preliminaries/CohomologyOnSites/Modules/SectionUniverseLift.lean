/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Modules/SectionUniverseLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Abelian.DeltaFunctor.ComponentIso
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.HomologicalAlgebra.Homology.AlternatingCofaceMapComplex
public import Preliminaries.ModulesOnSites.RingedToposHom
public import Preliminaries.ModulesOnSites.Topologies.GlobalPresentationComparison
public import Preliminaries.SheavesOnSpaces.OpenImmersion.Restriction
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import SchemeTheory.Descent.AssociatedModule.BaseRingedSite
public import SchemeTheory.Descent.AssociatedModule.FullOnFree
public import SchemeTheory.Descent.AssociatedModule.Quasicoherence
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleEssSurjReduction
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.EtaleCohomology.CechComparison.SmallEtaleHigherDirectImageVanishing
public import SchemeTheory.EtaleCohomology.EtaleZariskiCohomology
public import SchemeTheory.EtaleCohomology.SmallEtaleAbelianDerivedFunctors
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.ModulesOnSites.Sheaf.UliftForPresentationPreservesInjectives
public import Preliminaries.SitesAndSheaves.UniverseLiftDerived

/-!
# Cohomology of sheaves of modules and the universe of the sections

Let `R` be a sheaf of rings on a site `C` and `M` a sheaf of `R`-modules. The cohomology `H^n(C, M)`
is a derived functor on sheaves of modules with sections in a fixed universe. It does not depend on
this universe.

## Main definitions

* `DCAG.Cohomology.SiteModules.globalSectionsUliftIso`: the global sections commute with the lift to
  a larger universe.
* `DCAG.Cohomology.SiteModules.rightDerivedGlobalSectionsUliftIso`: so does the cohomology.

## References

* [Stacks Project, Tag 071H](https://stacks.math.columbia.edu/tag/071H)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe t u v r m

namespace DCAG.Cohomology.SiteModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{r})

/-- The global sections of the lift of `M` to a larger universe are the lift of the global sections
of `M`. -/
def globalSectionsUliftLinearEquiv (M : SheafOfModules.{m} R) :
    ULift.{t} M.sections ≃ₗ[RingCat.sectionsSubring R.obj]
      (SheafOfModules.uliftForPresentation.{u, v, r, m, t} M).sections where
  toFun x := (SheafOfModules.uliftForPresentation.{u, v, r, m, t} M).val.sectionsMk
    (fun X ↦ ULift.up (x.down.eval X))
    (fun _ _ f ↦ congrArg ULift.up (M.val.sections_property x.down f))
  invFun s := ULift.up (M.val.sectionsMk (fun X ↦ (s.eval X).down)
    (fun _ _ f ↦ congrArg ULift.down
      ((SheafOfModules.uliftForPresentation.{u, v, r, m, t} M).val.sections_property s f)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The functor of global sections commutes with the lift to a larger universe. -/
def globalSectionsUliftIso :
    globalSectionsFunctor.{u, v, r, m} R ⋙ ModuleCat.uliftFunctor.{t} _ ≅
      SheafOfModules.uliftForPresentationFunctor.{u, v, r, m, t} ⋙
        globalSectionsFunctor.{u, v, r, max t m} R :=
  NatIso.ofComponents (fun M ↦ (globalSectionsUliftLinearEquiv.{t} R M).toModuleIso)
    (fun _ ↦ rfl)

section Derived

-- The derived functors below are those for the abelian structure of Mathlib.
attribute [local instance 5000] SheafOfModules.instAbelian

variable [HasSheafify J AddCommGrpCat.{max v r}] [J.WEqualsLocallyBijective AddCommGrpCat.{max v r}]
  [HasSeparator (SheafOfModules.{max v r} R)] [HasInjectiveResolutions (SheafOfModules.{max v r} R)]
  [HasSheafify J AddCommGrpCat.{max u v r t}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v r t}]
  [HasInjectiveResolutions (SheafOfModules.{max u v r t} R)]

/-- The cohomology of the lift of a sheaf of `R`-modules to a universe that contains the site is the
lift of its cohomology, as modules over the ring of global sections of `R`. -/
def rightDerivedGlobalSectionsUliftIso (q : ℕ) :
    (globalSectionsFunctor.{u, v, r, max v r} R).rightDerived q ⋙
        ModuleCat.uliftFunctor.{max u v r t} _ ≅
      SheafOfModules.uliftForPresentationFunctor.{u, v, r, max v r, max u v r t} ⋙
        (globalSectionsFunctor.{u, v, r, max u v r t} R).rightDerived q := by
  let U := SheafOfModules.uliftForPresentationFunctor.{u, v, r, max v r, max u v r t} (R := R)
  have : U.PreservesInjectiveObjects :=
    SheafOfModules.uliftForPresentationFunctor_preservesInjectiveObjects.{u, v, r, t} R
  have : PreservesFiniteColimits U :=
    SheafOfModules.preservesFiniteColimits_uliftForPresentationFunctor.{u, v, r, max v r,
      max u v r t}
  have : U.Additive := ⟨fun {_ _ _ _} ↦ by ext; rfl⟩
  have : (ModuleCat.uliftFunctor.{max u v r t} (RingCat.sectionsSubring R.obj)).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  exact Functor.rightDerivedIsoOfSquare U _ _ _ (globalSectionsUliftIso.{max u v r t} R) q

end Derived

end DCAG.Cohomology.SiteModules
