/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedCohomologyProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Geometry.RingedSpace.Basic
public import Preliminaries.CohomologyOfSheaves.InternalHom.StructureSheafModulesMonoidal
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens

/-!
# The product on the cohomology of a derived tensor product

Let `K` and `L` be objects of the derived category of a ringed space `(X, O_X)`. The tensor product
of cocycles of K-flat representatives gives morphisms `Hⁱ(K) ⊗ Hʲ(L) ⟶ Hⁱ⁺ʲ(K ⊗^L L)`. With the
composition morphism they give the multiplication `Ext^a(L, M) ⊗ Ext^b(K, L) ⟶ Ext^{a + b}(K, M)` of
Ext sheaves.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Category Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

attribute [local instance] HasDerivedCategory.standard

attribute [local instance_reducible] CategoryTheory.sheafCompose
  DCAG.SheafOfModules.Tensor.ringSheaf

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive

attribute [local instance] monoidalSpace' symmetricSpace' monoidalPreadditiveSpace'
  monoidalClosedSpace'

/-- `- ⊗_{O_X} 𝒢` commutes with colimits. -/
local instance preservesColimitTensorRightSpace' {T : Type*} [Category T]
    (F : T ⥤ StructureSheafModules Rc) (N : StructureSheafModules Rc) :
    PreservesColimit F (tensorRight N) :=
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
    (J := Opens.grothendieckTopology X) Rc F N

/-- `- ⊗_{O_X} 𝒢` commutes with finite colimits. -/
local instance preservesFiniteColimitsTensorRight'
    (N : StructureSheafModules Rc) : PreservesFiniteColimits (tensorRight N) where
  preservesFiniteColimits _ := ⟨fun {_} ↦ inferInstance⟩

/-- `𝒢 ⊗_{O_X} -` commutes with finite colimits: the symmetry identifies it with
`- ⊗_{O_X} 𝒢`. -/
local instance preservesFiniteColimitsTensorLeft'
    (N : StructureSheafModules Rc) : PreservesFiniteColimits (tensorLeft N) :=
  preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight N).symm

end DCAG.SheafOfModules

end
