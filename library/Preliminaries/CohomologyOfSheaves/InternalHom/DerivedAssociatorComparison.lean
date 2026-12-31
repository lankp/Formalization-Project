/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedAssociatorComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorInternalHom
public import Preliminaries.CohomologyOfSheaves.InternalHom.StructureSheafModulesMonoidal
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalMonoidalStructure

/-!
# The associator of `D(O_X)` on K-flat complexes

Let `(X, O_X)` be a ringed space. On K-flat complexes `K`, `L`, `M` the associator of the derived
tensor product is the associator of the total tensor products of complexes, under the comparisons
`Q(K) ⊗^L Q(L) ⟶ Q(K ⊗ L)`.

## Main definitions

* `DCAG.SheafOfModules.derivedTensorComparisonHom`: the comparison `Q(K) ⊗^L Q(L) ⟶ Q(K ⊗ L)` for
  K-flat complexes.
* `DCAG.SheafOfModules.derivedAssociatorHom`: the associator of `D(O_X)`.

## Main results

* `DCAG.SheafOfModules.derivedAssociator_comparison`: the statement above.

## References

* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

attribute [local instance] DCAG.SheafOfModules.monoidalSpace'
  DCAG.SheafOfModules.symmetricSpace' DCAG.SheafOfModules.monoidalPreadditiveSpace'
  DCAG.SheafOfModules.monoidalClosedSpace'

/-- The tensor product of modules on a ringed space. -/
local instance monoidalCategoryModAC : MonoidalCategory (DerivedMonoidal.Mod Rc) :=
  SheafOfModules.monoidalCategorySheafTensor (J := Opens.grothendieckTopology X) Rc

/-- The tensor product of modules on a ringed space is additive in both variables. -/
local instance monoidalPreadditiveModAC : MonoidalPreadditive (DerivedMonoidal.Mod Rc) :=
  SheafOfModules.monoidalPreadditiveSheafTensor (J := Opens.grothendieckTopology X) Rc

/-- The tensor product of modules on a ringed space is symmetric. -/
local instance symmetricCategoryModAC : SymmetricCategory (DerivedMonoidal.Mod Rc) :=
  SheafOfModules.symmetricCategorySheafTensor (J := Opens.grothendieckTopology X) Rc

/-- The category of modules on a ringed space is monoidal closed. -/
@[instance_reducible]
local instance monoidalClosedModAC : MonoidalClosed (DerivedMonoidal.Mod Rc) :=
  SheafOfModules.monoidalClosedSheafTensor (J := Opens.grothendieckTopology X) Rc

variable [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ M, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Rc) (ComplexShape.up ℤ)]

attribute [local instance 10000] CochainComplex.symmetricCategory

/-- The tensor product of complexes of modules on a ringed space. -/
local instance (priority := 100000) monoidalCategoryStructComplexesAC :
    MonoidalCategoryStruct (CochainComplex (StructureSheafModules Rc) ℤ) := inferInstance

/-- The comparison `Q(K) ⊗^L Q(L) ⟶ Q(K ⊗ L)` for K-flat complexes `K` and `L`. -/
def derivedTensorComparisonHom (K L : CochainComplex (StructureSheafModules Rc) ℤ)
    (hK : KFlat Rc K) (hL : KFlat Rc L) :
    ((derivedTensor Rc).obj (DerivedCategory.Q.obj K)).obj (DerivedCategory.Q.obj L) ⟶
      DerivedCategory.Q.obj ((K ⊗ L : CochainComplex (StructureSheafModules Rc) ℤ)) :=
  ((derivedTensorAsSiteDatum Rc).comparison K L hK hL).hom

/-- The isomorphism between the derived tensor product and the tensor product of the localized
monoidal structure sends the comparison of K-flat complexes to the structure morphism of the
localization. -/
theorem reseatIso_comp_derivedTensorComparisonHom
    (K L : CochainComplex (StructureSheafModules Rc) ℤ)
    (hK : KFlat Rc K) (hL : KFlat Rc L) :
    letI : MonoidalCategory (DerivedCategory (StructureSheafModules Rc)) :=
      DerivedMonoidal.derivedMonoidal Rc
    (reseatIso (derivedTensorMonoidalIso Rc) (DerivedCategory.Q.obj K)
          (DerivedCategory.Q.obj L)).hom ≫ derivedTensorComparisonHom Rc K L hK hL =
      (CochainComplex.KFlatMonoidal.derivedTensorIso (DerivedMonoidal.Mod Rc)
        (DerivedMonoidal.exists_kFlat_resolution Rc) hK hL).hom :=
  DerivedMonoidal.reseatIso_comp_comparison Rc (derivedTensorAsSiteDatum Rc) K L hK hL

/-- The associator of total tensor products of complexes in `D(O_X)`. -/
def complexAssociatorHomSpace (K L M : CochainComplex (StructureSheafModules Rc) ℤ) :
    DerivedCategory.Q.obj
        (((K ⊗ L : CochainComplex (StructureSheafModules Rc) ℤ) ⊗ M :
          CochainComplex (StructureSheafModules Rc) ℤ)) ⟶
      DerivedCategory.Q.obj
        ((K ⊗ (L ⊗ M : CochainComplex (StructureSheafModules Rc) ℤ) :
          CochainComplex (StructureSheafModules Rc) ℤ)) :=
  DerivedCategory.Q.map (α_ K L M).hom

/-- The associator of the derived tensor product on `D(O_X)`. -/
def derivedAssociatorHom (A B C : DerivedCategory (StructureSheafModules Rc)) :
    ((derivedTensor Rc).obj (((derivedTensor Rc).obj A).obj B)).obj C ⟶
      ((derivedTensor Rc).obj A).obj (((derivedTensor Rc).obj B).obj C) :=
  letI := derivedMonoidalStructure Rc
  (α_ A B C).hom

/-- The morphism `f ⊗ 1` of derived tensor products. -/
def derivedWhiskerRight {A B : DerivedCategory (StructureSheafModules Rc)} (f : A ⟶ B)
    (C : DerivedCategory (StructureSheafModules Rc)) :
    ((derivedTensor Rc).obj A).obj C ⟶ ((derivedTensor Rc).obj B).obj C :=
  ((derivedTensor Rc).map f).app C

/-- The morphism `1 ⊗ g` of derived tensor products. -/
def derivedWhiskerLeft (A : DerivedCategory (StructureSheafModules Rc))
    {B C : DerivedCategory (StructureSheafModules Rc)} (g : B ⟶ C) :
    ((derivedTensor Rc).obj A).obj B ⟶ ((derivedTensor Rc).obj A).obj C :=
  ((derivedTensor Rc).obj A).map g

/-- For K-flat complexes `K`, `L`, `M`, the comparisons `Q(K) ⊗^L Q(L) ⟶ Q(K ⊗ L)` send the
associator of `D(O_X)` to the associator of the total tensor products. -/
theorem derivedAssociator_comparison (K L M : CochainComplex (StructureSheafModules Rc) ℤ)
    (hK : KFlat Rc K) (hL : KFlat Rc L) (hM : KFlat Rc M) :
    derivedWhiskerRight Rc (derivedTensorComparisonHom Rc K L hK hL)
          (DerivedCategory.Q.obj M) ≫
        derivedTensorComparisonHom Rc (K ⊗ L) M
            (DerivedMonoidal.kFlat_tensor_complexes Rc hK hL) hM ≫
          complexAssociatorHomSpace Rc K L M =
      derivedAssociatorHom Rc (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L)
            (DerivedCategory.Q.obj M) ≫
        derivedWhiskerLeft Rc (DerivedCategory.Q.obj K)
            (derivedTensorComparisonHom Rc L M hL hM) ≫
          derivedTensorComparisonHom Rc K (L ⊗ M) hK
            (DerivedMonoidal.kFlat_tensor_complexes Rc hL hM) :=
  let : MonoidalCategory (DerivedCategory (StructureSheafModules Rc)) :=
    DerivedMonoidal.derivedMonoidal Rc
  reseat_associator_comp_of_eq (derivedTensorMonoidalIso Rc)
    (DerivedMonoidal.canonicalUnitIso Rc)
    (complexAssociatorHomSpace Rc K L M)
    (reseatIso_comp_derivedTensorComparisonHom Rc K L hK hL)
    (reseatIso_comp_derivedTensorComparisonHom Rc L M hL hM)
    (reseatIso_comp_derivedTensorComparisonHom Rc (K ⊗ L) M
      (DerivedMonoidal.kFlat_tensor_complexes Rc hK hL) hM)
    (reseatIso_comp_derivedTensorComparisonHom Rc K (L ⊗ M) hK
      (DerivedMonoidal.kFlat_tensor_complexes Rc hL hM))
    (CochainComplex.KFlatMonoidal.associator_derivedTensorIso (DerivedMonoidal.Mod Rc)
      (DerivedMonoidal.exists_kFlat_resolution Rc) hK hL hM)

end DCAG.SheafOfModules

end
