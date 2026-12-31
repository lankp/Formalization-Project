/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackTensorCommShiftReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorCommShiftLegs
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorCommShiftTwo
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparison
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# The comparison of derived pullback and tensor product at K-flat complexes

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. The isomorphism
`Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L` on K-flat objects of the homotopy category is, at the classes of
K-flat complexes, the one for the complexes.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackTensor.kFlatQuotientY`: the functor from K-flat complexes to
  K-flat objects of the homotopy category.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.modelsComparison_hom_app_kFlatQuotient`: the comparison at
  the classes of K-flat complexes.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.DerivedPullbackTensor

universe u

attribute [local instance] HasDerivedCategory.standard

open AlgebraicGeometry.RingedSpace.KFlatDerivedPullback (Modules)
open CochainComplex.KFlatBifunctor (kFlatComplexes kFlatQuotient kFlatQuotientCommShift)

attribute [local implicit_reducible] structureSheafRing
  DCAG.KFlat.modulePullback

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The functor from the K-flat complexes of `O_Y`-modules to the K-flat objects of the homotopy
category. It is reducible since it only abbreviates `kFlatQuotient` for the tensor product. -/
abbrev kFlatQuotientY :=
  kFlatQuotient (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)

/-- At the classes of K-flat complexes `K₁` and `K₂`, the isomorphism `modelsComparison f` is
`modelComparison f K₁ K₂`, under the identification of the class of a complex in the derived
category with its image under `Q`. -/
theorem modelsComparison_hom_app_kFlatQuotient
    (K₁ K₂ : (kFlatComplexes (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)).FullSubcategory) :
    (modelsComparison f).hom.app ((kFlatQuotientY (Y := Y)).obj K₁,
        (kFlatQuotientY (Y := Y)).obj K₂) =
      (pullbackOfTensor f).map
          ((CochainComplex.KFlatBifunctor.kFlatQuotientCompQIso
              (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)).hom.app K₁ ×ₘ
            (CochainComplex.KFlatBifunctor.kFlatQuotientCompQIso
              (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)).hom.app K₂) ≫
        (modelComparison f K₁.obj K₂.obj K₁.property K₂.property).hom ≫
        (tensorOfPullbacks f).map
          ((CochainComplex.KFlatBifunctor.kFlatQuotientCompQIso
              (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)).inv.app K₁ ×ₘ
            (CochainComplex.KFlatBifunctor.kFlatQuotientCompQIso
              (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)).inv.app K₂) :=
  rfl

end DCAG.Cohomology.DerivedPullbackTensor

end
