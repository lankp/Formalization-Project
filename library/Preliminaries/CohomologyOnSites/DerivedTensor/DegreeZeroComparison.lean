/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/DegreeZeroComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Preliminaries.CohomologyOnSites.DerivedTensor.RightTExactness
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
import Preliminaries.Tags.StacksAttribute

/-!
# Degree-zero bookkeeping for the derived tensor product

A map out of an object of `D^{≤ 0}` into a module placed in degree zero is determined by what
it does on `H⁰`; in particular it vanishes as soon as its effect on `H⁰` does. For two modules
placed in degree zero and a K-flat left factor, the derived tensor product has `H⁰` the
ordinary tensor product of the two modules. Together these say that a map
`I ⊗^L_O G ⟶ G'[0]` out of a derived tensor product of two modules is zero as soon as the
induced map `I ⊗_O G ⟶ G'` is.

## Main definitions

* `DCAG.SheafOfModules.DerivedTensorProduct.tensorSingleIso`: `I[0] ⊗^L_O G[0]` is
  `(I ⊗_O G)[0]` when `I[0]` is K-flat.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated

universe w v u d

namespace DCAG.SheafOfModules.DerivedTensorProduct

open AlgebraicGeometry

variable {X : RingedSite.{u, v, w}}
  [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasDerivedCategory.{d} (RingedSite.Modules.{u, v, w} X)]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]

/-- The derived tensor product of two modules placed in degree zero is their ordinary tensor
product placed in degree zero, provided the left factor placed in degree zero is K-flat. -/
def tensorSingleIso (T : DerivedTensorProduct.{u, v, w, d} X)
    (I G : RingedSite.Modules.{u, v, w} X)
    (hI : IsKFlat X.O ((CochainComplex.singleFunctor (RingedSite.Modules.{u, v, w} X) 0).obj I)) :
    (T.tensor.obj ((DerivedCategory.singleFunctor (RingedSite.Modules.{u, v, w} X) 0).obj I)).obj
        ((DerivedCategory.singleFunctor (RingedSite.Modules.{u, v, w} X) 0).obj G) ≅
      (DerivedCategory.singleFunctor (RingedSite.Modules.{u, v, w} X) 0).obj
        (((DCAG.SheafOfModules.Tensor.sheafTensor X.O).obj I).obj G) :=
  T.comparisonLeft _ _ hI ≪≫
    DerivedCategory.Q.mapIso
      (HomologicalComplex.mapBifunctorSingleIso
        (DCAG.SheafOfModules.Tensor.sheafTensor X.O) I G)

end DCAG.SheafOfModules.DerivedTensorProduct

end
