/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafTensorAdditiveOnOpens.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.Topology.Sheaves.Sheaf
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.TotalComplexDescent

/-!
# The tensor product of sheaves of modules on a topological space is additive

## Main results

* `DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive`: the instances of an arbitrary
  site, for the site of open subsets.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace DCAG.Topology.SheafTensorAdditiveOnOpens

/-- `⊗_{𝒪_Y}` is additive in its first variable, for a sheaf of commutative rings `Rc` on the
open-cover site of a space `Y`. -/
scoped instance sheafTensorAdditive {Y : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} Y) :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive :=
  haveI : HasSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{u} :=
    hasSheafifyEssentiallySmallSite.{_, _, _, _, u} _ _
  haveI : (Opens.grothendieckTopology Y).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{_, _, _, _, u} _
  DCAG.SheafOfModules.Tensor.sheafTensor_additive.{u, u, u, u, u}
    (J := Opens.grothendieckTopology Y) Rc

/-- `ℱ ⊗_{𝒪_Y} -` is additive, for a sheaf of commutative rings `Rc` on the open-cover site of a
space `Y`. -/
scoped instance sheafTensorObjAdditive {Y : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} Y)
    (M : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Rc)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Rc).obj M).Additive :=
  haveI : HasSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{u} :=
    hasSheafifyEssentiallySmallSite.{_, _, _, _, u} _ _
  haveI : (Opens.grothendieckTopology Y).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{_, _, _, _, u} _
  DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{u, u, u, u, u}
    (J := Opens.grothendieckTopology Y) Rc M

/-- The total complexes `Tot(K₁ ⊗_{𝒪_Y} K₂)` of the tensor double complexes exist, for a sheaf of
commutative rings `Rc` on the open-cover site of a space `Y`. -/
scoped instance hasMapBifunctorSheafTensor {Y : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} Y)
    (K₁ K₂ : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} Rc)) ℤ) :
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor Rc)
      (ComplexShape.up ℤ) :=
  haveI : HasSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{u} :=
    hasSheafifyEssentiallySmallSite.{_, _, _, _, u} _ _
  haveI : (Opens.grothendieckTopology Y).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{_, _, _, _, u} _
  DCAG.SheafOfModules.Tensor.hasMapBifunctor_sheafTensor (J := Opens.grothendieckTopology Y)
    Rc K₁ K₂

end DCAG.Topology.SheafTensorAdditiveOnOpens

end
