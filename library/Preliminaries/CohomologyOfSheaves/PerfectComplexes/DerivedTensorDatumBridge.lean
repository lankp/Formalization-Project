/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/DerivedTensorDatumBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: corrected; reduced to the declarations that this library needs; names of modules.
It was changed by Pat Lank in 2026; results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TensorProduct
import Preliminaries.Tags.StacksAttribute

/-!
# Transporting derived tensor product data on a ringed site

A derived tensor product datum `DCAG.SheafOfModules.DerivedTensorProduct Y` on a ringed site `Y`
has the same fields as a datum `DCAG.DerivedTensor.RingedSite.DerivedTensorProduct Y.O` for its
structure sheaf, so it can be read as one with the same bifunctor. As a consequence, on a ringed
space the derived tensor product `DCAG.SheafOfModules.derivedTensor` of two perfect objects is
perfect.

## Main definitions

* `DCAG.SheafOfModules.DerivedTensorProduct.toRingedSiteDatum`: a derived tensor product
  datum on a ringed site `Y`, read as one for the structure sheaf `Y.O`.

## Main results

* `AlgebraicGeometry.RingedSpace.isPerfect_derivedTensor`: on a ringed space the derived tensor
  product `DCAG.SheafOfModules.derivedTensor` of two perfect objects is perfect.

## References

* [Stacks Project, Lemma 20.46.6 (Tag 09J5)](https://stacks.math.columbia.edu/tag/09J5)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.SheafOfModules

universe u d

namespace DCAG.SheafOfModules.DerivedTensorProduct

variable (Y : AlgebraicGeometry.RingedSite.{u, u, u})
  [HasSheafify Y.J AddCommGrpCat.{u}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (AlgebraicGeometry.RingedSite.Modules Y)]
  [(Tensor.sheafTensor.{u, u, u} Y.O).Additive]
  [∀ M, ((Tensor.sheafTensor.{u, u, u} Y.O).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (AlgebraicGeometry.RingedSite.Modules Y) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Y.O) (ComplexShape.up ℤ)]

/-- A derived tensor product datum on a ringed site `Y`, read as a derived tensor product datum
for its structure sheaf `Y.O`, with the same fields. -/
def toRingedSiteDatum (T : DCAG.SheafOfModules.DerivedTensorProduct Y) :
    DCAG.DerivedTensor.RingedSite.DerivedTensorProduct Y.O where
  tensor := T.tensor
  comparison := T.comparison
  comparison_naturality := T.comparison_naturality
  comparisonRight := T.comparisonRight
  comparisonRight_naturality := T.comparisonRight_naturality
  comparisonRight_eq_comparison := T.comparisonRight_eq_comparison
  comparisonLeft := T.comparisonLeft
  comparisonLeft_naturality := T.comparisonLeft_naturality
  comparisonLeft_eq_comparison := T.comparisonLeft_eq_comparison
  toTensor := T.toTensor
  toTensor_naturality := T.toTensor_naturality
  toTensor_eq_comparisonRight := T.toTensor_eq_comparisonRight
  toTensor_eq_comparisonLeft := T.toTensor_eq_comparisonLeft
  commShift₂ := T.commShift₂
  exact_left := T.exact_left
  exact_right := T.exact_right
  toTensor_commShift₂ := T.toTensor_commShift₂

end DCAG.SheafOfModules.DerivedTensorProduct

namespace AlgebraicGeometry.RingedSpace

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSpace.{u, u})
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(Tensor.sheafTensor.{u, u, u} X.sheaf).Additive]
  [∀ M, ((Tensor.sheafTensor.{u, u, u} X.sheaf).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} X.sheaf)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor X.sheaf) (ComplexShape.up ℤ)]

/-- On a ringed space the derived tensor product `DCAG.SheafOfModules.derivedTensor` takes a
pair of perfect objects of `D(O_X)` to a perfect object. -/
@[stacks 09J5 "at the derived tensor product of the internal Hom development"]
theorem isPerfect_derivedTensor
    (K L : DerivedCategory (StructureSheafModules X.sheaf))
    (hK : IsPerfect (X := X) K)
    (hL : IsPerfect (X := X) L) :
    IsPerfect (X := X)
      (((derivedTensor X.sheaf).obj K).obj L) :=
  isPerfect_derivedTensorProduct X
    (DCAG.SheafOfModules.DerivedTensorProduct.toRingedSiteDatum (ringedSite X.sheaf)
      (canonicalDerivedTensorProduct (ringedSite X.sheaf))) K L hK hL

end AlgebraicGeometry.RingedSpace

end
