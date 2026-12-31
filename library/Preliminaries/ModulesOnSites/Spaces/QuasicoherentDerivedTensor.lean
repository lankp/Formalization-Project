/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentDerivedTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Preliminaries.CohomologyOnSites.DerivedTensor.Interface
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite
import Preliminaries.ModulesOnSites.Sheaf.TensorQuasicoherentOnSite

/-!
# Tensor products of quasi-coherent sheaves of modules

## References

* [Stacks Project, Tag 03L6](https://stacks.math.columbia.edu/tag/03L6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w d

namespace DCAG.SheafOfModules.DerivedTensorProduct

open AlgebraicGeometry

section Underived

variable {X : AlgebraicGeometry.RingedSite.{u, v, w}}
  [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The tensor product of two quasi-coherent sheaves of modules on a ringed site is quasi-coherent.
-/
@[ega "I 9.1.1" "more general", ega "IV 8.2.7" "case A = O_S"]
theorem isQuasicoherentOnSite_sheafTensor
    (M N : AlgebraicGeometry.RingedSite.Modules.{u, v, w} X)
    (hM : M.IsQuasicoherentOnSite) (hN : N.IsQuasicoherentOnSite) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O).obj M).obj
      N).IsQuasicoherentOnSite :=
  @DCAG.SheafOfModules.TensorLocalProperties.tensorSheaf_isQuasicoherentOnSite
    _ _ X.J (AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat X) _ _
    X.O M N hM hN

end Underived

end DCAG.SheafOfModules.DerivedTensorProduct
