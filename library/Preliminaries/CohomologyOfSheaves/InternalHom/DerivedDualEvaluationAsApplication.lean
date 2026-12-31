/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedDualEvaluationAsApplication.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedApplicationCompositionReduction
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedApplicationRightUnitLaw
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedApplicationUnitLaw
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsNaturality

/-!
# The evaluation of the derived dual

Let `L` be an object of the derived category of a ringed space `(X, O_X)`. The evaluation morphism
`RSheafHom(L, O_X) ⊗^L L ⟶ O_X` of the derived internal Hom is the evaluation of the dual `L^∨`.

## Main results

* `DCAG.SheafOfModules.derivedSheafHomCounit_structureSheaf_eq_derivedDualEvaluation`: the statement
  above.

## References

* [Stacks Project, Tag 0FPC](https://stacks.math.columbia.edu/tag/0FPC)
* [Stacks Project, Tag 0FPU](https://stacks.math.columbia.edu/tag/0FPU)
* [Stacks Project, Tag 08DI](https://stacks.math.columbia.edu/tag/08DI)
* [Stacks Project, Tag 08I1](https://stacks.math.columbia.edu/tag/08I1)
* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
* [Stacks Project, Tag 0A8V](https://stacks.math.columbia.edu/tag/0A8V)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

attribute [local instance 100000] HasDerivedCategory.standard
attribute [local instance] derivedMonoidalStructure

attribute [local implicit_reducible] TopCat.Sheaf CategoryTheory.sheafCompose Tensor.ringSheaf

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ A, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj A).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Rc) (ComplexShape.up ℤ)]

/-- The evaluation morphism `RSheafHom(L, M) ⊗^L L ⟶ M` at `M = O_X` is the evaluation of the dual
`L^∨`. -/
theorem derivedSheafHomCounit_structureSheaf_eq_derivedDualEvaluation
    (L : DerivedCategory (StructureSheafModules Rc)) :
    derivedSheafHomCounit Rc L (RingedSite.derivedStructureSheaf (ringedSite Rc)) =
      RingedSite.derivedDualEvaluation (ringedSite Rc) L := by
  rw [derivedSheafHomCounit_eq, derivedSheafHomTensorEquiv_eq,
    RingedSite.derivedDualEvaluation_eq]

end DCAG.SheafOfModules

end
