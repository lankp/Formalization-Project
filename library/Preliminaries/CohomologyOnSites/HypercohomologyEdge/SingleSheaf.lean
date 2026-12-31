/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/HypercohomologyEdge/SingleSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphism
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.SingleObject

/-!
# The hypercohomology edge morphism at a sheaf in one degree

Let `(C, O)` be a ringed site, `U` an object of `C`, `M` a sheaf of `O`-modules and `a` an integer.
The edge morphism `H^a(U, M[-a]) ⟶ Γ(U, M)` is an isomorphism.

## Main definitions

* `DCAG.Cohomology.HypercohomologyEdge.cohomologyPresheafSingleIso`: the presheaf
  `V ↦ H^a(V, M[-a])` is the presheaf underlying `M`.

## Main results

* `DCAG.Cohomology.HypercohomologyEdge.isIso_hypercohomologyEdge_app_single`: the edge morphism is
  an isomorphism.

## References

* [Stacks Project, Tag 0BKZ](https://stacks.math.columbia.edu/tag/0BKZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Cohomology.HypercohomologyEdge

universe u v wRing wModule g

attribute [local instance] HasDerivedCategory.standard

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J RingCat.{wRing})
  [HasSheafify J AddCommGrpCat.{wModule}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{wModule}]
  [IsGrothendieckAbelian.{g} (SheafOfModules.{wModule} O)]
  [EnoughInjectives (SheafOfModules.{wModule} O)]

omit [IsGrothendieckAbelian.{g} (SheafOfModules.{wModule} O)]
  [EnoughInjectives (SheafOfModules.{wModule} O)] in
/-- The isomorphism between the presheaf of cohomology in degree `a` of the sheaf `M`, placed in
degree `a`, and the presheaf underlying `M`. -/
def cohomologyPresheafSingleIso (M : SheafOfModules.{wModule} O) (a : ℤ) :
    (DerivedCategory.homologyFunctor (PresheafOfModules.{wModule} O.obj) a).obj
        ((derivedSectionsPresheaf O).obj
          ((DerivedCategory.singleFunctor (SheafOfModules.{wModule} O) a).obj M)) ≅
      (SheafOfModules.forget O).obj M :=
  DCAG.DerivedFunctor.homologyTotalRightDerivedSingleSelfIso (SheafOfModules.forget O)
    (derivedSectionsPresheaf O)
    ((homotopySectionsPresheaf O).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{wModule} O) (ComplexShape.up ℤ)))
    DCAG.Cohomology.Localization.enoughKInjectives M a

/-- The edge morphism in degree `a` at a sheaf of modules placed in degree `a` is an isomorphism
over every object of the site. -/
theorem isIso_hypercohomologyEdge_app_single (U : C) (M : SheafOfModules.{wModule} O) (a : ℤ) :
    IsIso ((hypercohomologyEdge O U a).app
      ((DerivedCategory.singleFunctor (SheafOfModules.{wModule} O) a).obj M)) := by
  have : IsIso ((PresheafOfModules.sheafificationAdjunction (𝟙 O.obj)).unit.app
      ((DerivedCategory.homologyFunctor (PresheafOfModules.{wModule} O.obj) a).obj
        ((derivedSectionsPresheaf O).obj
          ((DerivedCategory.singleFunctor (SheafOfModules.{wModule} O) a).obj M)))) :=
    Adjunction.isIso_unit_app_of_iso _ (cohomologyPresheafSingleIso O M a)
  rw [isIso_hypercohomologyEdge_app_iff, cohomologyPresheafUnit_app]
  exact Functor.map_isIso _ _

end DCAG.Cohomology.HypercohomologyEdge

end
