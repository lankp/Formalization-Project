/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FreeTensorFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FreePowerSheaf
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence

/-!
# The tensor product of two free sheaves of modules

## Main definitions

* `DCAG.SheafOfModules.freeTensorFreeIso`: the tensor product of the free sheaves of modules on `I`
  and `K` is free on `I × K`.
* `DCAG.SheafOfModules.tensorIsoFree`: the tensor product of two sheaves of modules isomorphic to
  free ones is free.

## References

* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
* [Stacks Project, Tag 01CJ](https://stacks.math.columbia.edu/tag/01CJ)
* [Stacks Project, Tag 01CK](https://stacks.math.columbia.edu/tag/01CK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe v u w

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The tensor product of two free sheaves of modules is free on the product of the two index types.
-/
noncomputable def freeTensorFreeIso (I K : Type w) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor Osharp).obj (_root_.SheafOfModules.free (R :=
        CategoryTheory.Sheaf.toRingCat J Osharp) I)).obj (_root_.SheafOfModules.free (R :=
        CategoryTheory.Sheaf.toRingCat J Osharp) K) ≅
      _root_.SheafOfModules.free (R := CategoryTheory.Sheaf.toRingCat J Osharp) (I × K) :=
  haveI : HasColimitsOfShape (Discrete I)
      (PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Osharp).obj) :=
    PresheafOfModules.hasColimitsOfShape _ _
  haveI : HasColimitsOfShape (Discrete I)
      (_root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Osharp)) :=
    _root_.SheafOfModules.instHasColimitsOfShapeOfPresheafOfModulesObjFunctorOppositeRingCatIsSheaf
      _ _
  haveI : ∀ X : Type w, HasColimitsOfShape (Discrete X)
      (PresheafOfModules.{w} (DCAG.commRingSheafToRingSheaf Osharp).obj) :=
    fun _ => PresheafOfModules.hasColimitsOfShape _ _
  haveI : HasColimitsOfShape (Discrete I)
      (_root_.SheafOfModules.{w} (DCAG.commRingSheafToRingSheaf Osharp)) :=
    _root_.SheafOfModules.instHasColimitsOfShapeOfPresheafOfModulesObjFunctorOppositeRingCatIsSheaf
      _ _
  haveI := DCAG.preservesColimitsOfSize_sheafTensorRight.{v, u, w, w} Osharp
    (_root_.SheafOfModules.free (R := DCAG.commRingSheafToRingSheaf Osharp) K)
  PreservesCoproduct.iso
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} Osharp).flip.obj
        (_root_.SheafOfModules.free (R := DCAG.commRingSheafToRingSheaf Osharp) K))
      (fun _ : I => _root_.SheafOfModules.unit (DCAG.commRingSheafToRingSheaf Osharp)) ≪≫
    Sigma.mapIso (fun _ : I => DCAG.TensorCoherence.tensorSheafUnitIso
      (_root_.SheafOfModules.free (R := DCAG.commRingSheafToRingSheaf Osharp) K)) ≪≫
    _root_.SheafOfModules.freeSigmaIso (fun _ : I => K) ≪≫
    (_root_.SheafOfModules.freeFunctor).mapIso (Equiv.sigmaEquivProd I K).toIso

/-- The tensor product of two sheaves of modules isomorphic to free ones is free, on the product of
the two index types. -/
noncomputable def tensorIsoFree
    {A B : _root_.SheafOfModules.{w} (CategoryTheory.Sheaf.toRingCat J Osharp)} {I K : Type w}
    (eA : A ≅ _root_.SheafOfModules.free (R := CategoryTheory.Sheaf.toRingCat J Osharp) I)
    (eB : B ≅ _root_.SheafOfModules.free (R := CategoryTheory.Sheaf.toRingCat J Osharp) K) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor Osharp).obj A).obj B ≅
      _root_.SheafOfModules.free (R := CategoryTheory.Sheaf.toRingCat J Osharp) (I × K) :=
  (((DCAG.SheafOfModules.Tensor.sheafTensor Osharp).mapIso eA).app _ ≪≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor Osharp).obj _).mapIso eB) ≪≫ freeTensorFreeIso J I
          K

end DCAG.SheafOfModules

end
