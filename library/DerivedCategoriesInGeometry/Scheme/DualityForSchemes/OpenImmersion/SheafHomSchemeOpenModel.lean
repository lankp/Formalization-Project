/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/OpenImmersion/SheafHomSchemeOpenModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.InternalHomSiteEquivalence
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.DerivedSheafHomSliceModel
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.AlgebraicGeometry.Restrict
public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.InternalHomComplex
public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import Preliminaries.HomologicalAlgebra.Homology.QuasiIso
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.Relocalization
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi

/-!
# The slice site over an open and the open subscheme as ringed sites

For an open `U` of a scheme `S`, the slice site `Opens S / U` and the site of the scheme `U` are
equivalent ringed sites.

## Main definitions

* `DCAG.SheafOfModules.schemeOpenPhi`: the isomorphism of sheaves of rings over the equivalence.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open DCAG.PresheafOfModules.InternalHom

namespace DCAG.SheafOfModules

universe u

variable {S : Scheme.{u}} (U : S.Opens)

/-- The functor from opens of `U` to `Opens S / U` is the inclusion of a dense subsite. -/
instance overEquivalenceSymmFunctorIsDenseSubsite :
    U.overEquivalence.symm.functor.IsDenseSubsite
      (ringedSite U.toScheme.sheaf).J ((ringedSite S.sheaf).over U).J :=
  inferInstanceAs (U.overEquivalence.inverse.IsDenseSubsite
    (Opens.grothendieckTopology ↥U) ((Opens.grothendieckTopology ↥S).over U))

/-- The functor from `Opens S / U` to opens of `U` is the inclusion of a dense subsite. -/
instance overEquivalenceSymmInverseIsDenseSubsite :
    U.overEquivalence.symm.inverse.IsDenseSubsite
      ((ringedSite S.sheaf).over U).J (ringedSite U.toScheme.sheaf).J :=
  inferInstanceAs (U.overEquivalence.functor.IsDenseSubsite
    ((Opens.grothendieckTopology ↥S).over U) (Opens.grothendieckTopology ↥U))

/-- The functor from opens of `U` to `Opens S / U` is continuous. -/
instance overEquivalenceSymmFunctorIsContinuous :
    U.overEquivalence.symm.functor.IsContinuous
      (ringedSite U.toScheme.sheaf).J ((ringedSite S.sheaf).over U).J :=
  inferInstanceAs (U.overEquivalence.inverse.IsContinuous
    (Opens.grothendieckTopology ↥U) ((Opens.grothendieckTopology ↥S).over U))

/-- The functor from `Opens S / U` to opens of `U` is continuous. -/
instance overEquivalenceSymmInverseIsContinuous :
    U.overEquivalence.symm.inverse.IsContinuous
      ((ringedSite S.sheaf).over U).J (ringedSite U.toScheme.sheaf).J :=
  inferInstanceAs (U.overEquivalence.functor.IsContinuous
    ((Opens.grothendieckTopology ↥S).over U) (Opens.grothendieckTopology ↥U))

/-- The morphism of sheaves of rings of `AlgebraicGeometry.Scheme.Modules.overEquiv`, for the ringed
sites of `U` and of `Opens S / U`. It is reducible, so that pushforward along it is seen to be
`overEquiv`. -/
abbrev schemeOpenPhi :
    (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite U.toScheme.sheaf).O) ⟶
      ((U.overEquivalence.symm.functor).sheafPushforwardContinuous RingCat.{u}
        (ringedSite U.toScheme.sheaf).J ((ringedSite S.sheaf).over U).J).obj
        (DCAG.SheafOfModules.Tensor.ringSheaf ((ringedSite S.sheaf).over U).O) :=
  (U.overPullbackSheafEquivOver.app S.ringCatSheaf).inv

/-- The morphism of sheaves of rings of `AlgebraicGeometry.Scheme.Modules.overEquiv` is invertible.
-/
instance isIso_schemeOpenPhi : IsIso (schemeOpenPhi U) :=
  inferInstanceAs (IsIso (U.overPullbackSheafEquivOver.app S.ringCatSheaf).inv)

end DCAG.SheafOfModules

end
