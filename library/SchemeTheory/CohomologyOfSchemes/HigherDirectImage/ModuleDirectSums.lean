/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HigherDirectImage/ModuleDirectSums.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import Preliminaries.CohomologyOfSheaves.CechVanishingCriteria.OnABasis
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.SectionsOverAQuasiCompactOpen
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationIsomorphisms
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.ModuleAbelianComparison
public import Preliminaries.CohomologyOnSites.HigherDirectImage.FilteredColimits
public import Preliminaries.DerivedCategories.CoproductComparison
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.ToSheafColimits
public import Preliminaries.SitesAndSheaves.LocallyBijective
public import Preliminaries.SitesAndSheaves.QuasiCompact.ObjectsAndColimits
public import Preliminaries.Topology.Bases.QuasiCompactOpens
public import SchemeTheory.CohomologyOfSchemes.ColimitsHigherDirect.HigherDirectImage

/-!
# Higher direct images of direct sums of modules

## Main results

* `DCAG.AlgebraicGeometry.HigherDirectImage.preservesColimitsOfShape_discrete_rightDerived`: the
  higher direct images of modules along a quasi-compact and quasi-separated morphism commute with
  direct sums.

## References

* [Stacks Project, Tag 07TB](https://stacks.math.columbia.edu/tag/07TB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry

namespace DCAG.AlgebraicGeometry.HigherDirectImage

universe u

variable {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] (p : ℕ) (α : Type u)

/-- For a quasi-compact and quasi-separated morphism `f`, the abelian sheaf underlying `R^p f_* M`
commutes with direct sums in the module `M`. -/
theorem preservesColimitsOfShape_discrete_rightDerived_comp_toSheaf :
    PreservesColimitsOfShape (Discrete α)
      ((Scheme.Modules.pushforward f).rightDerived p ⋙
        SheafOfModules.toSheaf.{u} S.ringCatSheaf) := by
  have : PreservesColimitsOfShape (Discrete α) (SheafOfModules.toSheaf.{u} X.ringCatSheaf) :=
    SheafOfModules.preservesColimitsOfShape_toSheaf X.ringCatSheaf
  have : PreservesColimitsOfShape (Discrete α)
      (((Opens.map f.base).sheafPushforwardContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology S) (Opens.grothendieckTopology X)).rightDerived p) :=
    DCAG.Cohomology.SchemeColimits.higherDirectImage_preservesColimitsOfShape_discrete f p α
  exact (preservesColimitsOfShape_iff_of_natIso (rightDerivedPushforwardToSheafIso f p).symm).mp
    (comp_preservesColimitsOfShape (SheafOfModules.toSheaf.{u} X.ringCatSheaf) _)

/-- **Stacks 07TB.** For a quasi-compact and quasi-separated morphism `f : X ⟶ S`, the functor `R^p
f_* : Mod(𝒪_X) ⥤ Mod(𝒪_S)` commutes with direct sums. -/
theorem preservesColimitsOfShape_discrete_rightDerived :
    PreservesColimitsOfShape (Discrete α)
      ((Scheme.Modules.pushforward f).rightDerived p) := by
  have : HasColimitsOfShape (Discrete α) AddCommGrpCat.{u} := inferInstance
  have : HasColimitsOfShape (Discrete α)
      (Sheaf (Opens.grothendieckTopology S.carrier) AddCommGrpCat.{u}) :=
    CategoryTheory.Sheaf.instHasColimitsOfShape
  have htoS : PreservesColimitsOfShape (Discrete α)
      (SheafOfModules.toSheaf.{u} S.ringCatSheaf : S.Modules ⥤ _) :=
    SheafOfModules.preservesColimitsOfShape_toSheaf S.ringCatSheaf
  have hforgetab := preservesColimitsOfShape_discrete_rightDerived_comp_toSheaf f p α
  refine preservesColimitsOfShape_discrete_of_isIso_sigmaComparison _ fun M ↦ ?_
  have hcomp : IsIso (sigmaComparison
      ((Scheme.Modules.pushforward f).rightDerived p ⋙
        SheafOfModules.toSheaf.{u} S.ringCatSheaf) M) :=
    isIso_sigmaComparison_of_preservesColimit _ M hforgetab.preservesColimit
  have hforget := isIso_sigmaComparison_of_preservesColimit
    (SheafOfModules.toSheaf.{u} S.ringCatSheaf)
    (fun j ↦ ((Scheme.Modules.pushforward f).rightDerived p).obj (M j))
    htoS.preservesColimit
  exact isIso_sigmaComparison_of_isIso_comp ((Scheme.Modules.pushforward f).rightDerived p)
    (SheafOfModules.toSheaf.{u} S.ringCatSheaf) M
    (inferInstance : Functor.ReflectsIsomorphisms (SheafOfModules.toSheaf.{u} S.ringCatSheaf))
    hcomp hforget

end DCAG.AlgebraicGeometry.HigherDirectImage

end
