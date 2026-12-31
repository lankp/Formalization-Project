/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/FourierMukai/FlatSingleTensorHomology.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.ExternalTensor.SingleComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.LeftTensorNotation
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatCokernel
public import Preliminaries.CohomologyOnSites.DerivedTensor.FlatHomologyComparison
public import Preliminaries.ModulesOnSites.Sheaf.FlatTwoOutOfThree
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat

/-!
# The cohomology of a derived tensor product with a flat module

For a flat module `N` on a scheme and a complex `K`, the cohomology of `K ⊗^𝐋 N[0]` is
`H^i(K) ⊗ N`. So tensoring with `N[0]` preserves lower bounds.

## Main definitions

* `AlgebraicGeometry.homologyTensorSingleFlatIso`: `H^i(K ⊗^𝐋 N[0]) ≅ H^i(K) ⊗ N`.

## Main results

* `AlgebraicGeometry.isGE_tensorSingleFlat`: if `K` has no cohomology below `n`, neither has
  `K ⊗^𝐋 N[0]`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.DerivedTensor.RingedSite

universe u

namespace AlgebraicGeometry

attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive

attribute [local instance 100000] HasDerivedCategory.standard

variable (W : Scheme.{u})

/-- `H^i(K ⊗^𝐋 N[0]) ≅ H^i(K) ⊗ N` for a flat module `N` and a complex `K` on a scheme. -/
def homologyTensorSingleFlatIso (K : DerivedCategory W.Modules) (N : W.Modules)
    (hN : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := W.toRingedSpace.sheaf) N)
    (i : ℤ) :
    (DerivedCategory.homologyFunctor W.Modules i).obj
        ((dtenLeft W K).obj ((DerivedCategory.singleFunctor W.Modules 0).obj N)) ≅
      Scheme.Modules.tensorObjRingedSpace W
        ((DerivedCategory.homologyFunctor W.Modules i).obj K) N :=
  letI e : DerivedCategory.Q.obj ((DerivedCategory.Q (C := W.Modules)).objPreimage K) ≅ K :=
    (DerivedCategory.Q (C := W.Modules)).objObjPreimageIso K
  (DerivedCategory.homologyFunctor W.Modules i).mapIso
      (((derivedTensorProductFunctor W.toRingedSpace.sheaf).mapIso e).app
        ((DerivedCategory.singleFunctor W.Modules 0).obj N)).symm ≪≫
    homologyTensorFlatIso W.toRingedSpace.sheaf N hN
      ((DerivedCategory.Q (C := W.Modules)).objPreimage K) i ≪≫
    ((DCAG.SheafOfModules.Tensor.sheafTensor W.sheaf).mapIso
      (((DerivedCategory.homologyFunctorFactors W.Modules i).app
          ((DerivedCategory.Q (C := W.Modules)).objPreimage K)).symm ≪≫
        (DerivedCategory.homologyFunctor W.Modules i).mapIso e)).app N

/-- The tensor product of a zero module with a module is zero. -/
theorem isZero_tensorObjRingedSpace_of_isZero (A N : W.Modules) (hA : IsZero A) :
    IsZero (Scheme.Modules.tensorObjRingedSpace W A N) :=
  have : ((DCAG.SheafOfModules.Tensor.sheafTensor W.sheaf).flip.obj N).Additive :=
    sheafTensorFlipObjAdditive W N
  have := Functor.preservesZeroMorphisms_of_additive
    (F := (DCAG.SheafOfModules.Tensor.sheafTensor W.sheaf).flip.obj N)
  Functor.map_isZero ((DCAG.SheafOfModules.Tensor.sheafTensor W.sheaf).flip.obj N) hA

/-- If `K` has no cohomology below degree `n` and `N` is flat, then `K ⊗^𝐋 N[0]` has no cohomology
below degree `n`. -/
theorem isGE_tensorSingleFlat (K : DerivedCategory W.Modules) (N : W.Modules)
    (hN : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := W.toRingedSpace.sheaf) N)
    (n : ℤ) [K.IsGE n] :
    ((dtenLeft W K).obj ((DerivedCategory.singleFunctor W.Modules 0).obj N)).IsGE n :=
  (DerivedCategory.isGE_iff _ n).2 fun j hj ↦
    IsZero.of_iso
      (isZero_tensorObjRingedSpace_of_isZero W
        ((DerivedCategory.homologyFunctor W.Modules j).obj K) N
        (DerivedCategory.isZero_of_isGE K n j hj))
      (homologyTensorSingleFlatIso W K N hN j)

end AlgebraicGeometry
