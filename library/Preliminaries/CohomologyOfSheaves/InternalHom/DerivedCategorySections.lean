/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedCategorySections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsOnDerivedObjects
import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsOverAnObjectNaturality
public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.InternalHomComplexQuasiIso
import Preliminaries.Tags.StacksAttribute

/-!
# Sections of the derived internal Hom on a ringed space

Let `(X, O_X)` be a ringed space and let `L`, `M` be objects of the derived category `D(O_X)`.
For every open `U ⊆ X` the degree-zero hypercohomology over `U` of the derived internal Hom
`RSheafHom(L, M)` is the group of morphisms between the restrictions to `U`:

`H⁰(U, RSheafHom(L, M)) = Hom_{D(O_U)}(L|_U, M|_U)`,

and in particular, taking `U = X`,

`H⁰(X, RSheafHom(L, M)) = Hom_{D(O_X)}(L, M)`.

Both identifications are additive. They say that the derived internal Hom is an internal Hom
for the derived category: its degree-zero cohomology recovers the morphism groups, locally over
every open as well as globally.

## Main results

* `DCAG.SheafOfModules.derivedSheafHomSectionsEquiv`: the identification over an open `U`, and
  `DCAG.SheafOfModules.derivedSheafHomSectionsEquiv_naturality`: it is natural in both
  variables.
* `DCAG.SheafOfModules.derivedSheafHomGlobalSectionsEquiv`: the identification globally.

## Implementation notes

A topological space together with a sheaf of commutative rings on it is a ringed site, namely
the site of its opens with the open-cover topology, and under that reading the derived internal
Hom of the space, its derived global sections and its derived sections over an open are those of
the site. So both statements are the ones for a ringed site, read off along
`DCAG.SheafOfModules.ringedSite` as the K-injectivity of the internal Hom complex out of a
K-flat complex is.

The restriction `L|_U` of an object of `D(O_X)` is the functor induced on derived categories by
restriction of sheaves of modules to the slice site over `U`,
`CategoryTheory.Functor.mapDerivedCategory` of `SheafOfModules.overFunctor`; its exactness is
taken as a hypothesis, as it is for a ringed site, rather than deduced from the sheafification
hypotheses on every slice.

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

/-- **Stacks 08DK globally.** For objects `L`, `M` of `D(O_X)` the degree-zero global
hypercohomology of the derived internal Hom `RSheafHom(L, M)` is the group of morphisms
`L ⟶ M` in the derived category of `O_X`-modules. -/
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

/-- **Stacks 08DK over an open.** For objects `L`, `M` of `D(O_X)` and an open `U ⊆ X` the
degree-zero hypercohomology over `U` of the derived internal Hom `RSheafHom(L, M)` is the group
of morphisms `L|_U ⟶ M|_U` in the derived category of `O_U`-modules. -/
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
