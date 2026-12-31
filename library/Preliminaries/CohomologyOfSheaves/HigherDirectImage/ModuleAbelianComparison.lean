/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HigherDirectImage/ModuleAbelianComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.CohomologyOnSites.HigherDirectImage.ModulePushforwardComparison

/-!
# Higher direct images of a module on a scheme and of its underlying abelian sheaf

For a morphism of schemes `f : X ⟶ Y` and a sheaf of `𝒪_X`-modules, the abelian sheaf underlying
the higher direct image of the module is the higher direct image of the underlying abelian sheaf.

## Main definitions

* `DCAG.AlgebraicGeometry.HigherDirectImage.rightDerivedPushforwardToSheafIso`: this comparison,
  naturally in the module.

## References

* [Stacks Project, Tag 01F1](https://stacks.math.columbia.edu/tag/01F1)
* [Stacks Project, Tag 0D6J](https://stacks.math.columbia.edu/tag/0D6J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry

namespace DCAG.AlgebraicGeometry.HigherDirectImage

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The abelian sheaf underlying `R^p f_*` of a sheaf of modules on a scheme is `R^p f_*` of the
underlying abelian sheaf, naturally in the module. It is
`DCAG.Cohomology.SiteModulePushforward.rightDerivedPushforwardToSheafIso` for the small Zariski
sites. -/
def rightDerivedPushforwardToSheafIso (p : ℕ) :
    (Scheme.Modules.pushforward f).rightDerived p ⋙
        SheafOfModules.toSheaf.{u} Y.ringCatSheaf ≅
      SheafOfModules.toSheaf.{u} X.ringCatSheaf ⋙
        ((Opens.map f.base).sheafPushforwardContinuous AddCommGrpCat.{u}
          (Opens.grothendieckTopology Y.carrier)
          (Opens.grothendieckTopology X.carrier)).rightDerived p :=
  DCAG.Cohomology.SiteModulePushforward.rightDerivedPushforwardToSheafIso
    (Opens.grothendieckTopology Y.carrier) (Opens.grothendieckTopology X.carrier)
    (Opens.map f.base) X.ringCatSheaf Y.ringCatSheaf f.toRingCatSheafHom p

end DCAG.AlgebraicGeometry.HigherDirectImage

end
