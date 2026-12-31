/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedDualPairing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorDual
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorInternalHom
public import Preliminaries.CohomologyOnSites.Perfect.DualityPairing
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens

/-!
# The evaluation of the derived dual on a ringed space

Let `K` be an object of the derived category of a ringed space `(X, O_X)` with dual
`K^∨ = RSheafHom(K, O_X)`.

## Main definitions

* `DCAG.SheafOfModules.derivedDualEvaluation`: the evaluation `K^∨ ⊗^L K ⟶ O_X`.

## References

* [Stacks Project, Tag 0FPC](https://stacks.math.columbia.edu/tag/0FPC)
* [Stacks Project, Tag 0FPU](https://stacks.math.columbia.edu/tag/0FPU)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 08DI](https://stacks.math.columbia.edu/tag/08DI)
* [Stacks Project, Tag 0FFP](https://stacks.math.columbia.edu/tag/0FFP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)

attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.hasMapBifunctorSheafTensor

/-- The evaluation `K^∨ ⊗^L K ⟶ O_X` of the dual `K^∨ = RSheafHom(K, O_X)`. It corresponds to the
identity of `K^∨` under the bijection between morphisms `A ⟶ RSheafHom(K, O_X)` and
`A ⊗^L K ⟶ O_X`. -/
def derivedDualEvaluation (K : DerivedCategory (StructureSheafModules Rc)) :
    letI := derivedMonoidalStructure Rc
    MonoidalCategoryStruct.tensorObj (C := DerivedCategory (StructureSheafModules Rc))
        (derivedDual Rc K) K ⟶
      𝟙_ (DerivedCategory (StructureSheafModules Rc)) :=
  RingedSite.derivedDualEvaluation (ringedSite Rc) K

end DCAG.SheafOfModules

end
