/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedImmersionCohomology/GlobalSheafCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.CohomologyPresheafComparison
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionCohomology.Basic

/-!
# Cohomology groups of the direct image along a closed immersion

For a closed immersion of schemes `v : Z ⟶ X` and a sheaf of modules `G` on `Z`, `Hⁿ(Z, G) ≅ Hⁿ(X,
v_* G)` as abelian groups.

## Main results

* `DCAG.Cohomology.ClosedImmersion.hgroupPushforwardIso`: this isomorphism.

## References

* [Stacks Project, Tag 01EX](https://stacks.math.columbia.edu/tag/01EX)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace DCAG.Cohomology.ClosedImmersion

universe u

attribute [local instance] HasDerivedCategory.standard

variable {Z X : Scheme.{u}} (v : Z ⟶ X)

/-- For a closed immersion `v : Z ⟶ X` and a sheaf of modules `G` on `Z`, the isomorphism `Hⁿ(Z, G)
≅ Hⁿ(X, v_* G)` of abelian groups. -/
noncomputable def hgroupPushforwardIso [IsClosedImmersion v]
    (G : Z.Modules) (n : ℕ) :
    Hgroup Z.ringCatSheaf ⊤ n G ≅
      Hgroup X.ringCatSheaf ⊤ n
        ((Scheme.Modules.pushforward v).obj G) :=
  ((DCAG.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso
      Z.ringCatSheaf ⊤ n).app G).symm ≪≫
    (Iso.refl _ : (forget₂ (ModuleCat.{u} Γ(Z, ⊤)) AddCommGrpCat.{u}).obj
        (((moduleGlobalSections Z).rightDerived n).obj G) ≅
      (forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat.{u}).obj
        ((ModuleCat.restrictScalars v.appTop.hom).obj
          (((moduleGlobalSections Z).rightDerived n).obj G))) ≪≫
    (forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat.{u}).mapIso
      (cohomologyObjIsoPushforward v G n).symm ≪≫
    (DCAG.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso
      X.ringCatSheaf ⊤ n).app ((Scheme.Modules.pushforward v).obj G)

end DCAG.Cohomology.ClosedImmersion

end
