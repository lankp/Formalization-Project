/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedCategorySections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.InternalHomComplex
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsOnDerivedObjects
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.HomologicalAlgebra.Homology.QuasiIso
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
public import Preliminaries.SitesAndSheaves.GlobalSections
import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsOverAnObjectNaturality

/-!
# Sections of the derived internal Hom on a ringed space

Let `L` and `M` be objects of the derived category of a ringed space `(X, O_X)`. The cohomology of
degree zero of `RSheafHom(L, M)` over an open `U` is the group of morphisms `L|_U ⟶ M|_U`.

## Main definitions

* `DCAG.SheafOfModules.derivedSheafHomGlobalSectionsEquiv`: the isomorphism
  `H⁰(X, RSheafHom(L, M)) ≅ Hom(L, M)`.
* `DCAG.SheafOfModules.derivedSheafHomSectionsEquiv`: the isomorphism
  `H⁰(U, RSheafHom(L, M)) ≅ Hom(L|_U, M|_U)`.

## References

* [Stacks Project, Tag 08DK](https://stacks.math.columbia.edu/tag/08DK)
* [Stacks Project, Tag 08JA](https://stacks.math.columbia.edu/tag/08JA)
* [Stacks Project, Tag 0A8T](https://stacks.math.columbia.edu/tag/0A8T)
* [Stacks Project, Tag 0A8R](https://stacks.math.columbia.edu/tag/0A8R)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open DCAG.Cohomology.ModuleSections

namespace DCAG.SheafOfModules

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ A, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj A).Additive]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc))
      (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Rc) (ComplexShape.up ℤ)]

/-- For objects `L`, `M` of `D(O_X)`, the group `H⁰(X, RSheafHom(L, M))` is the group of morphisms
`L ⟶ M`. -/
@[stacks 08DK "global sections"]
def derivedSheafHomGlobalSectionsEquiv (L M : DerivedCategory (StructureSheafModules Rc)) :
    ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
        ((derivedModuleGlobalSections (ringedSite Rc)).obj
          (((RingedSite.derivedSheafHomBifunctor (ringedSite Rc)).obj (op L)).obj M)) :
        Type u) ≃+ (L ⟶ M) :=
  RingedSite.derivedSheafHomGlobalSectionsEquiv (ringedSite Rc) L M

variable (U : Opens X)
  [PreservesFiniteLimits (SheafOfModules.overFunctor.{u} (structureSheaf Rc) U)]
  [PreservesFiniteColimits (SheafOfModules.overFunctor.{u} (structureSheaf Rc) U)]

/-- For objects `L`, `M` of `D(O_X)` and an open `U`, the group `H⁰(U, RSheafHom(L, M))` is the
group of morphisms `L|_U ⟶ M|_U` in the derived category of `O_U`-modules. -/
@[stacks 08DK "sections over an open"]
def derivedSheafHomSectionsEquiv (L M : DerivedCategory (StructureSheafModules Rc)) :
    ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
        ((DCAG.Cohomology.Localization.derivedSectionsOverObject (ringedSite Rc) U).obj
          (((RingedSite.derivedSheafHomBifunctor (ringedSite Rc)).obj (op L)).obj M)) :
        Type u) ≃+
      ((SheafOfModules.overFunctor.{u} (structureSheaf Rc) U).mapDerivedCategory.obj L ⟶
        (SheafOfModules.overFunctor.{u} (structureSheaf Rc) U).mapDerivedCategory.obj M) := by
  letI : PreservesFiniteLimits
      (SheafOfModules.overFunctor.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite Rc).O) U) :=
    ‹PreservesFiniteLimits (SheafOfModules.overFunctor.{u} (structureSheaf Rc) U)›
  letI : PreservesFiniteColimits
      (SheafOfModules.overFunctor.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite Rc).O) U) :=
    ‹PreservesFiniteColimits (SheafOfModules.overFunctor.{u} (structureSheaf Rc) U)›
  exact RingedSite.derivedSheafHomSectionsEquiv (ringedSite Rc) U L M

end DCAG.SheafOfModules

end
