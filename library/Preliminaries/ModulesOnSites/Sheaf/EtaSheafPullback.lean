/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/EtaSheafPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.Categories.Equivalence.PowIntertwiner
public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.EtaSheaf
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso
public import Preliminaries.Tags.StacksAttribute

/-!
# The inverse image of an invertible ideal is invertible

## References

* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
-/

@[expose] public section

attribute [local instance_reducible] TopCat.Sheaf CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf DCAG.SheafOfModules.TensorSheafification.structureSheaf

open AlgebraicGeometry CategoryTheory

open DCAG.SheafOfModules.TensorPower (isEquivalence_tensorRightFunctor)

open DCAG.RingedSpace (pullbackFunctor comparisonBifunctorIso)

universe u

namespace DCAG.IdealTorsion.Eta

variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)

/-- The tensor product with an invertible module is an equivalence. -/
private noncomputable instance isEquivalence_tensorRightFunctorObj (Z : RingedSpace.{u})
    (L : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf)))
    [DCAG.SheafOfModules.IsInvertible Z.sheaf.obj
      ((DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf)).property L] :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} Z.sheaf).flip.obj L).IsEquivalence :=
  DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor Z.sheaf.obj
    ((DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf)).property L

/-- The inverse image of an invertible module along a morphism of ringed spaces is invertible. -/
instance isInvertible_pullbackIdeal
    (I : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf)))
    [h : DCAG.SheafOfModules.IsInvertible Y.sheaf.obj
      ((DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf)).property I] :
    DCAG.SheafOfModules.IsInvertible X.sheaf.obj
      ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)).property ((pullbackFunctor f).obj I) :=
  letI : DCAG.SheafOfModules.IsInvertible Y.presheaf
      (Presheaf.isSheaf_comp_of_isSheaf _ Y.presheaf (forget₂ CommRingCat RingCat) Y.IsSheaf) I :=
    h
  DCAG.RingedSpace.modulePullback_isInvertible f I

end DCAG.IdealTorsion.Eta
