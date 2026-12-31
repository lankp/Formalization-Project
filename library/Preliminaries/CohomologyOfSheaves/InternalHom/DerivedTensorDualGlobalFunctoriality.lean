/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorDualGlobalFunctoriality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.CommutingSquares
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedCategorySections
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorDual
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsNaturality
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.CohomologyOnSites.Perfect.DualityPairing
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Effaceable
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic

/-!
# Functoriality of `H⁰(X, M ⊗^L L^∨) ⟶ Hom(L, M)`

Let `L` be an object of the derived category of a ringed space `(X, O_X)`. The map
`H⁰(X, M ⊗^L L^∨) ⟶ Hom(L, M)` induced by the canonical morphism `M ⊗^L L^∨ ⟶ RSheafHom(L, M)` is
natural in `M`.

## Main results

* `DCAG.SheafOfModules.derivedSheafHomGlobalSectionsEquiv_naturality_target`: the isomorphism
  `H⁰(X, RSheafHom(L, M)) ≅ Hom(L, M)` is natural in `M`.

## References

* [Stacks Project, Tag 08I1](https://stacks.math.columbia.edu/tag/08I1)
* [Stacks Project, Tag 08JD](https://stacks.math.columbia.edu/tag/08JD)
* [Stacks Project, Tag 08DK](https://stacks.math.columbia.edu/tag/08DK)
* [Stacks Project, Tag 08JA](https://stacks.math.columbia.edu/tag/08JA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open DCAG.Cohomology.ModuleSections

namespace DCAG.SheafOfModules

universe u

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local implicit_reducible] CategoryTheory.sheafCompose

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- For `ψ : M ⟶ M'`, the isomorphism `H⁰(X, RSheafHom(L, M)) ≅ Hom(L, M)` sends the map induced by
`RSheafHom(L, ψ)` to composition with `ψ`. -/
theorem derivedSheafHomGlobalSectionsEquiv_naturality_target
    (L : DerivedCategory (StructureSheafModules Rc))
    {M M' : DerivedCategory (StructureSheafModules Rc)} (ψ : M ⟶ M')
    (ξ : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      ((derivedModuleGlobalSections (ringedSite Rc)).obj
        (((derivedSheafHom Rc).obj (op L)).obj M)) : Type u)) :
    derivedSheafHomGlobalSectionsEquiv Rc L M'
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
          ((derivedModuleGlobalSections (ringedSite Rc)).map
            (((derivedSheafHom Rc).obj (op L)).map ψ)) ξ) =
      derivedSheafHomGlobalSectionsEquiv Rc L M ξ ≫ ψ :=
  RingedSite.derivedSheafHomGlobalSectionsEquiv_naturality_target (ringedSite Rc) L ψ ξ

end DCAG.SheafOfModules

end
