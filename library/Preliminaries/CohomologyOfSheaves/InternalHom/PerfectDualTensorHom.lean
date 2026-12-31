/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/PerfectDualTensorHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedCompositionPerfect
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorDual

/-!
# The morphism `M ⊗^L K^∨ ⟶ RSheafHom(K, M)` for a perfect object on a ringed space

## Main results

* `DCAG.SheafOfModules.isIso_derivedTensorDualToSheafHom_of_isPerfect`: for a perfect object `K` of
  the derived category of a ringed space and any `M`, the canonical morphism is an isomorphism.

## References

* [Stacks Project, Tag 08I1](https://stacks.math.columbia.edu/tag/08I1)
* [Stacks Project, Tag 08JJ](https://stacks.math.columbia.edu/tag/08JJ)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : Opens X, HasSheafify ((Opens.grothendieckTopology X).over V) AddCommGrpCat.{u}]
  [∀ V : Opens X, ((Opens.grothendieckTopology X).over V).WEqualsLocallyBijective
    AddCommGrpCat.{u}]
  [∀ V : Opens X, HasWeakSheafify ((Opens.grothendieckTopology X).over V) AddCommGrpCat.{u}]
  [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ M, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Rc) (ComplexShape.up ℤ)]

/-- For a perfect object `K` of `D(O_X)` and any `M`, the canonical morphism
`M ⊗^L K^∨ ⟶ RSheafHom(K, M)` is an isomorphism. See also [SGA 6, Expose I, 7.7]. -/
@[stacks 08DQ "the first isomorphism"]
theorem isIso_derivedTensorDualToSheafHom_of_isPerfect
    (K M : DerivedCategory (StructureSheafModules Rc))
    (hK : (ringedSite Rc).IsPerfect K) :
    IsIso (derivedTensorDualToSheafHom Rc K M) :=
  RingedSite.isIso_derivedTensorDualToSheafHom_of_isPerfect (ringedSite Rc)
    (canonicalDerivedTensorProduct (ringedSite Rc)) K M hK

end DCAG.SheafOfModules

end
