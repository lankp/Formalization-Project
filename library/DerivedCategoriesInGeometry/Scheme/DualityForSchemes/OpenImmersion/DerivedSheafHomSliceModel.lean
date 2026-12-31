/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/OpenImmersion/DerivedSheafHomSliceModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedRestrictionToOpens
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion

/-!
# Restriction of the derived internal Hom to an open subscheme: the slice site

Let `U` be an open subscheme of a scheme `X`. Modules on `U` are modules on the slice site
`Opens X / U`, or modules on the scheme `U`. This file compares the two derived restriction functors
and reads the isomorphism `RSheafHom(K, L)|_U ≅ RSheafHom(K|_U, L|_U)` [Stacks, Tag 08DL] on the
slice site through the comparison.

## Main definitions

* `DCAG.SheafOfModules.derivedOverFunctorEquiv`: the two derived restriction functors agree.
* `DCAG.SheafOfModules.derivedSheafHomSchemeRestriction`: the restriction of `RSheafHom(K, L)` along
  `U.ι` in terms of the slice site.

## References

* [Stacks Project, Tag 08DL](https://stacks.math.columbia.edu/tag/08DL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace DCAG.SheafOfModules

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X : Scheme.{u}} (U : X.Opens)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [HasSheafify ((Opens.grothendieckTopology X).over U) AddCommGrpCat.{u}]
  [PreservesFiniteLimits (SheafOfModules.overFunctor.{u} X.ringCatSheaf U)]
  [PreservesFiniteColimits (SheafOfModules.overFunctor.{u} X.ringCatSheaf U)]

/-- The equivalence from modules on the slice site over `U` to modules on the scheme `U` is
additive. -/
instance overEquivFunctorAdditive : ((Scheme.Modules.overEquiv U).functor).Additive :=
  inferInstanceAs (U.sheafOfModulesEquivOver X.ringCatSheaf).functor.Additive

/-- Derived restriction to the slice site over `U`, followed by the equivalence with modules on the
scheme `U`, is derived restriction along `U.ι`. -/
def derivedOverFunctorEquiv :
    (SheafOfModules.overFunctor.{u} X.ringCatSheaf U).mapDerivedCategory ⋙
        ((Scheme.Modules.overEquiv U).functor).mapDerivedCategory ≅
      (Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory :=
  @Dualizing.mapDerivedCategoryCompNatIso _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (SheafOfModules.overFunctor_additive.{u, u, u, u} X.ringCatSheaf U)
    (overEquivFunctorAdditive U) (Scheme.Modules.restrictFunctor_additive U.ι)
    (inferInstanceAs
      (PreservesFiniteLimits (SheafOfModules.overFunctor.{u} X.ringCatSheaf U)))
    (inferInstanceAs
      (PreservesFiniteColimits (SheafOfModules.overFunctor.{u} X.ringCatSheaf U)))
    (inferInstanceAs (PreservesFiniteLimits (Scheme.Modules.overEquiv U).functor))
    (inferInstanceAs (PreservesFiniteColimits (Scheme.Modules.overEquiv U).functor))
    (inferInstanceAs (PreservesFiniteLimits (Scheme.Modules.restrictFunctor U.ι)))
    (inferInstanceAs (PreservesFiniteColimits (Scheme.Modules.restrictFunctor U.ι)))
    (Scheme.Modules.overFunctorEquiv U)

/-- The restriction of `RSheafHom(K, L)` along `U.ι` is the derived internal Hom of the restrictions
on the slice site over `U`, read on the scheme `U`. -/
def derivedSheafHomSchemeRestriction
    (K L : DerivedCategory (StructureSheafModules X.sheaf)) :
    (Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj
        (((RingedSite.derivedSheafHomBifunctor (ringedSite X.sheaf)).obj (op K)).obj L) ≅
      ((Scheme.Modules.overEquiv U).functor).mapDerivedCategory.obj
        (((RingedSite.derivedSheafHomBifunctor ((ringedSite X.sheaf).over U)).obj
            (op ((derivedRestrict X.sheaf U).obj K))).obj
          ((derivedRestrict X.sheaf U).obj L)) :=
  ((derivedOverFunctorEquiv U).app _).symm ≪≫
    ((Scheme.Modules.overEquiv U).functor).mapDerivedCategory.mapIso
      (derivedSheafHomRestrictionIso X.sheaf U K L)

end DCAG.SheafOfModules

end
