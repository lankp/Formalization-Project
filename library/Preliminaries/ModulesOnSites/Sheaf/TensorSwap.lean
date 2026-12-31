/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Differentials/BoxProductRightOperator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of
modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.TensorPresentations
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace

/-!
# The braiding of a tensor product of sheaves of modules

The braiding of a tensor product of sheaves of modules interchanges the factors of a pure tensor.

## Main results

* `DCAG.SheafOfModules.TensorPresentations.tensorSheafSwap_app_toTensorSheafSection`

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace TensorProduct
open CategoryTheory.MonoidalCategory

namespace DCAG.SheafOfModules.TensorPresentations

/-- **The braiding of a tensor product of sheaves of modules on a pure tensor.** The isomorphism
`F ⊗ G ≅ G ⊗ F` of [Stacks, Tag 01CA] carries the section coming from `m ⊗ n` to the section
coming from `n ⊗ m`. -/
theorem tensorSheafSwap_app_toTensorSheafSection (X : AlgebraicGeometry.RingedSpace.{u, u})
    (F G : SheafOfModules.{u} (structureSheafRing X))
    (U : TopologicalSpace.Opens X.carrier) (m : F.val.obj (op U)) (n : G.val.obj (op U)) :
    ((tensorSheafSwap X F G).hom.val.app (op U)).hom
        (TensorStalkRingedSpace.toTensorSheafSection X F G (op U) (m ⊗ₜ[X.presheaf.obj (op U)] n))
      = TensorStalkRingedSpace.toTensorSheafSection X G F (op U)
        (n ⊗ₜ[X.presheaf.obj (op U)] m) := by
  let : MonoidalCategory (PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat RingCat)) :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)
  let : SymmetricCategory (PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat RingCat)) :=
    PresheafOfModulesOfCommRing.symmetricCategory (R := X.presheaf)
  exact DCAG.SheafOfModules.Tensor.unit_naturality_apply (β_ F.val G.val).hom (op U)
    (m ⊗ₜ[X.presheaf.obj (op U)] n)

end DCAG.SheafOfModules.TensorPresentations
