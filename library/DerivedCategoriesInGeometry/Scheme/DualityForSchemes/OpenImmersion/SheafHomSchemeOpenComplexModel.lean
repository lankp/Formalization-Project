/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/OpenImmersion/SheafHomSchemeOpenComplexModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.DerivedSheafHomSliceModel
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.SheafHomSchemeOpenModel
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.DerivedTensor.ShortComplexDiagramHomology
public import Preliminaries.CohomologyOnSites.InternalHom.PushforwardAlongEquivalence
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.LeftDerivedFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncGEResolutions
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.ModulesOnSites.ExtensionByZeroUnitSections
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Presheaf.SliceExtensionFormula
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits

/-!
# Restriction of the derived internal Hom to an open subscheme

For an open subscheme `U` of a scheme `S`, `RSheafHom(K, L)|_U ≅ RSheafHom(K|_U, L|_U)`
[Stacks, Tag 08DL], where restriction is Mathlib's restriction along `U.ι`.

## Main definitions

* `DCAG.SheafOfModules.derivedSheafHomSchemeOpenIso`: the derived internal Hom of the slice site
  over `U` is that of the scheme `U`.
* `DCAG.SheafOfModules.derivedSheafHomSchemeRestrictionIso`: the isomorphism above.

## References

* [Stacks Project, Tag 08DL](https://stacks.math.columbia.edu/tag/08DL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace DCAG.SheafOfModules

universe u

attribute [local instance] HasDerivedCategory.standard

variable {S : Scheme.{u}} (U : S.Opens)

/-- The equivalence of modules on the slice site over `U` with modules on the scheme `U` commutes
with the derived internal Hom. -/
def derivedSheafHomSchemeOpenIso
    (K L : DerivedCategory (_root_.SheafOfModules.{u} (S.ringCatSheaf.over U))) :
    ((Scheme.Modules.overEquiv U).functor).mapDerivedCategory.obj
        (((RingedSite.derivedSheafHomBifunctor
          ((ringedSite S.sheaf).over U)).obj (op K)).obj L) ≅
      ((RingedSite.derivedSheafHomBifunctor (ringedSite U.toScheme.sheaf)).obj
        (op (((Scheme.Modules.overEquiv U).functor).mapDerivedCategory.obj K))).obj
          (((Scheme.Modules.overEquiv U).functor).mapDerivedCategory.obj L) :=
  RingedSite.equivalenceDerivedSheafHomIso
    (X := (ringedSite S.sheaf).over U) (Y := ringedSite U.toScheme.sheaf)
    U.overEquivalence.symm (schemeOpenPhi U) (hφ := isIso_schemeOpenPhi U)
    (hlim := inferInstanceAs (PreservesFiniteLimits (Scheme.Modules.overEquiv U).functor))
    (hcolim := inferInstanceAs (PreservesFiniteColimits (Scheme.Modules.overEquiv U).functor))
    K L

section Restriction

variable [HasSheafify (Opens.grothendieckTopology S) AddCommGrpCat.{u}]
  [HasSheafify ((Opens.grothendieckTopology S).over U) AddCommGrpCat.{u}]
  [PreservesFiniteLimits (_root_.SheafOfModules.overFunctor.{u} S.ringCatSheaf U)]
  [PreservesFiniteColimits (_root_.SheafOfModules.overFunctor.{u} S.ringCatSheaf U)]

/-- The derived internal Hom commutes with restriction to an open subscheme:
`RSheafHom(K, L)|_U ≅ RSheafHom(K|_U, L|_U)` [Stacks, Tag 08DL]. -/
def derivedSheafHomSchemeRestrictionIso
    (K L : DerivedCategory (StructureSheafModules S.sheaf)) :
    (Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj
        (((RingedSite.derivedSheafHomBifunctor (ringedSite S.sheaf)).obj (op K)).obj L) ≅
      ((RingedSite.derivedSheafHomBifunctor (ringedSite U.toScheme.sheaf)).obj
        (op ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj K))).obj
          ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj L) :=
  derivedSheafHomSchemeRestriction U K L ≪≫
    derivedSheafHomSchemeOpenIso U ((derivedRestrict S.sheaf U).obj K)
      ((derivedRestrict S.sheaf U).obj L) ≪≫
    ((RingedSite.derivedSheafHomBifunctor (ringedSite U.toScheme.sheaf)).mapIso
      ((derivedOverFunctorEquiv U).app K).symm.op).app _ ≪≫
    ((RingedSite.derivedSheafHomBifunctor (ringedSite U.toScheme.sheaf)).obj
      (op ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj K))).mapIso
        ((derivedOverFunctorEquiv U).app L)

end Restriction

end DCAG.SheafOfModules

end
