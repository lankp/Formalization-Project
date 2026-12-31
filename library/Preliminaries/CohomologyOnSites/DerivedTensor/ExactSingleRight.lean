/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/ExactSingleRight.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.CohomologyOnSites.DerivedTensor.DerivedSymmetryAndUnit
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorSingleSecondFactor

/-!
# Derived tensor product with a module whose tensor functor is exact

Let `L` be a sheaf of modules on a ringed site such that `- ⊗ L` is an exact functor `F`. Then
`L`, placed in degree zero, is K-flat, and for every `K ∈ D(𝒪)` the derived tensor product
`K ⊗^𝐋 L[0]` is `F` applied to `K` degreewise: `K ⊗^𝐋 L[0] ≅ F(K)`. This applies to every
invertible module, for which `- ⊗ L` is an autoequivalence.

## Main results

* `DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.kFlat_single_of_tensor_eq`
* `DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.singleRightIsoOfExact`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.DerivedTensor.RingedSite

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K L : CochainComplex (Modules X.O) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O) (ComplexShape.up ℤ)]

namespace DerivedTensorProduct

variable (T : DerivedTensorProduct X.O) (L : Modules X.O) (F : Modules X.O ⥤ Modules X.O)
  [hFa : F.Additive] [hFl : PreservesFiniteLimits F] [hFc : PreservesFiniteColimits F]
  (hF : (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).flip.obj L = F)

include hF in
/-- A module `L` for which `- ⊗ L` is exact is K-flat when placed in degree zero. -/
theorem kFlat_single_of_tensor_eq :
    DCAG.SheafOfModules.KFlat X.O
      ((HomologicalComplex.single (Modules X.O) (ComplexShape.up ℤ) 0).obj L) := by
  subst hF
  exact CochainComplex.KFlatBifunctor.kFlat_single_of_exact
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O) _ 0
    (fun G hG k =>
      (hG k).map ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).flip.obj L))

/-- **Derived tensor product with a module with exact tensor functor.** If `- ⊗ L` is the exact
functor `F`, then `K ⊗^𝐋 L[0] ≅ F(K)`, with `F` extended to the derived category. -/
def singleRightIsoOfExact (K : DerivedModules X.O) :
    (T.tensor.obj K).obj ((DerivedCategory.singleFunctor (Modules X.O) 0).obj L) ≅
      F.mapDerivedCategory.obj K :=
  ((T.tensor.mapIso (RingedSite.kFlatModelIso X K)).app _).symm ≪≫
    T.comparisonRight (RingedSite.kFlatModel X K) _ (kFlat_single_of_tensor_eq X L F hF) ≪≫
    DerivedCategory.Q.mapIso
      (CochainComplex.KFlatBifunctor.totalSingleIso
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O)
        (RingedSite.kFlatModel X K) L ≪≫
       eqToIso (by subst hF; rfl)) ≪≫
    (F.mapDerivedCategoryFactors.app (RingedSite.kFlatModel X K)).symm ≪≫
    F.mapDerivedCategory.mapIso (RingedSite.kFlatModelIso X K)

end DerivedTensorProduct

end DCAG.DerivedTensor.RingedSite

end
