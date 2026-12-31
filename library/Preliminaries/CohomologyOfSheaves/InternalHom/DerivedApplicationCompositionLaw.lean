/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedApplicationCompositionLaw.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedComposition
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorDual
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorInternalHom
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens

/-!
# The morphism `M ⊗^L L^∨ ⟶ RSheafHom(L, M)` as a composition

## Main results

* `DCAG.SheafOfModules.derivedTensorDualToSheafHom_eq_whiskerRight_composition`: the canonical
  morphism is the composition morphism after the identification of `M` with `RSheafHom(O_X, M)`.

## References

* [Stacks Project, Tag 0FPC](https://stacks.math.columbia.edu/tag/0FPC)
* [Stacks Project, Tag 0A8V](https://stacks.math.columbia.edu/tag/0A8V)
* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
* [Stacks Project, Tag 08I1](https://stacks.math.columbia.edu/tag/08I1)
* [Stacks Project, Tag 0FFP](https://stacks.math.columbia.edu/tag/0FFP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local implicit_reducible] CategoryTheory.sheafCompose Tensor.ringSheaf

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)

attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.hasMapBifunctorSheafTensor

/-- The canonical morphism `M ⊗^L L^∨ ⟶ RSheafHom(L, M)` is the isomorphism `M ≅ RSheafHom(O_X, M)`
tensored with `L^∨`, followed by the composition morphism with middle object `O_X`. -/
theorem derivedTensorDualToSheafHom_eq_whiskerRight_composition
    (L M : DerivedCategory (StructureSheafModules Rc)) :
    (letI := derivedMonoidalStructure Rc
    derivedTensorDualToSheafHom Rc L M =
      MonoidalCategoryStruct.whiskerRight (C := DerivedCategory (StructureSheafModules Rc))
            (RingedSite.derivedStructureSheafHomIso (ringedSite Rc) M).inv
            (derivedDual Rc L) ≫
        derivedSheafHomComposition Rc L
          (RingedSite.derivedStructureSheaf (ringedSite Rc)) M) :=
  derivedTensorDualToSheafHom_eq_composition Rc L M

end DCAG.SheafOfModules

end
