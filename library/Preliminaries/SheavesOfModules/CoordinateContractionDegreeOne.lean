/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Koszul/Sheaf/CoordinateContractionDegreeOne.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.ContractionCocycle
public import SchemeTheory.Divisors.RegularSequence.KoszulAugmentation

/-!
# The Koszul differential in degree one

## Main results

* `SheafOfModules.TensorExteriorSymmetricAlgebras.koszulD_sheafifiedExteriorGenerator`: in degree
  one, the Koszul differential of a linear form `ξ` on the exterior algebra sends a section `e` of
  `F` to `ξ e`.
*
  `TensorExteriorSymmetricAlgebras.exteriorPieceZeroIsoUnit_koszulD_exteriorGenerator`:
  in degree one, the Koszul differential of a linear form `ξ` on the exterior powers sends a section
  `e` of `F` to `ξ e`.
* `DCAG.RegularSequence.KoszulChainData.chainXOneIso_inv_comp_coordKoszulD_comp_chainXZeroIsoUnit`:
  in degree one, the `j`-th coordinate contraction of a Koszul complex is that of the exterior
  powers.
* `DCAG.RegularSequence.KoszulChainData.chainXZeroIsoUnit_coordKoszulD_chainXOneIso_inv`: in degree
  one, the `j`-th coordinate contraction of a Koszul complex sends a section of the free module to
  its `j`-th coordinate.

## References

* [Stacks Project, Tag 062K](https://stacks.math.columbia.edu/tag/062K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace

universe v u w

namespace SheafOfModules.TensorExteriorSymmetricAlgebras

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasSheafify J AddCommGrpCat.{w}]
  {F : SheafOfModules.{w} (toRingCat J Osharp)} (A : TensorExteriorSymmetricAlgebras J F)

/-- In degree one, the Koszul differential of a linear form `ξ` on the exterior algebra sends a
section `e` of `F` to `ξ e`. -/
theorem koszulD_sheafifiedExteriorGenerator
    (ξ : PresheafOfModules.ExteriorFunctional.{v, u, w, w} F.val) (U : Cᵒᵖ) (e : F.val.obj U) :
    (SheafOfModules.koszulD J F ξ (show (0 : ℤ) + 1 = 1 by norm_num)).val.app U
        ((SheafOfModules.sheafifiedExteriorGenerator J F).val.app U e) =
      ξ.dual U e • (SheafOfModules.sheafifiedExteriorAlgebra J F).one.eval U :=
  (SheafOfModules.GradedAlgebra.eq_smul_one_of_isoUnit
    (SheafOfModules.sheafifiedExteriorAlgebra J F)
    (SheafOfModules.sheafifiedExteriorPieceZeroIso J F)
    (SheafOfModules.sheafifiedExteriorPieceZeroIso_one J F) U _ _
    (SheafOfModules.koszulD_exteriorGenerator J F ξ U e)).symm

/-- In degree one, the Koszul differential of a linear form `ξ` on the exterior powers sends a
section `e` of `F` to `ξ e`. -/
theorem exteriorPieceZeroIsoUnit_koszulD_exteriorGenerator
    (ξ : PresheafOfModules.ExteriorFunctional.{v, u, w, w} F.val) (U : Cᵒᵖ) (e : F.val.obj U) :
    A.exteriorPieceZeroIsoUnit.hom.val.app U
        ((A.koszulD ξ (show (0 : ℤ) + 1 = 1 by norm_num)).val.app U
          (A.exteriorGenerator.val.app U e)) = ξ.dual U e := by
  have hgen : (A.sheafifiedExteriorPieceIso 1).hom.val.app U
      ((SheafOfModules.sheafifiedExteriorGenerator J F).val.app U e) =
        A.exteriorGenerator.val.app U e :=
    SheafOfModules.hom_congr_app_apply A.sheafifiedExteriorPieceIso_generator U e
  have hinter : (A.koszulD ξ (show (0 : ℤ) + 1 = 1 by norm_num)).val.app U
      ((A.sheafifiedExteriorPieceIso 1).hom.val.app U
        ((SheafOfModules.sheafifiedExteriorGenerator J F).val.app U e)) =
      (A.sheafifiedExteriorPieceIso 0).hom.val.app U
        ((SheafOfModules.koszulD J F ξ (show (0 : ℤ) + 1 = 1 by norm_num)).val.app U
          ((SheafOfModules.sheafifiedExteriorGenerator J F).val.app U e)) :=
    SheafOfModules.hom_congr_app_apply
      (A.exterior_isExteriorAlgebra.sheafifiedPieceIso_hom_comp_koszulD ξ
        (show (0 : ℤ) + 1 = 1 by norm_num)) U _
  rw [← hgen, hinter, koszulD_sheafifiedExteriorGenerator,
    map_smul (ConcreteCategory.hom ((A.sheafifiedExteriorPieceIso 0).hom.val.app U)),
    A.sheafifiedExteriorPieceIso_one U]
  exact DCAG.RegularSequence.exteriorPieceZeroIsoUnit_smul_one_apply A U _

end SheafOfModules.TensorExteriorSymmetricAlgebras

namespace DCAG.RegularSequence.KoszulChainData

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasSheafify J AddCommGrpCat.{w}]
  {ι : Type w} [DecidableEq ι] [Finite ι]
  {A : SheafOfModules.TensorExteriorSymmetricAlgebras J
    (SheafOfModules.free (R := toRingCat J Osharp) ι)}
  {g : SheafOfModules.free (R := toRingCat J Osharp) ι ⟶
    SheafOfModules.unit (toRingCat J Osharp)} (K : KoszulChainData A g)

/-- In degree one, the `j`-th coordinate contraction of a Koszul complex is that of the exterior
powers. -/
theorem chainXOneIso_inv_comp_coordKoszulD_comp_chainXZeroIsoUnit (j : ι) :
    K.chainXOneIso.inv ≫ K.coordKoszulD j (show (0 : ℤ) + 1 = 1 by norm_num)
        ≫ K.chainXZeroIsoUnit.hom =
      A.exteriorGenerator ≫ A.coordKoszulD j (show (0 : ℤ) + 1 = 1 by norm_num)
        ≫ A.exteriorPieceZeroIsoUnit.hom := by
  simp [chainXOneIso, chainXZeroIsoUnit, coordKoszulD, chainXIso,
    SheafOfModules.TensorExteriorSymmetricAlgebras.exteriorGeneratorIso_hom]

/-- In degree one, the `j`-th coordinate contraction of a Koszul complex sends a section of the free
module to its `j`-th coordinate. -/
theorem chainXZeroIsoUnit_coordKoszulD_chainXOneIso_inv (j : ι) (U : Cᵒᵖ)
    (e : (SheafOfModules.free (R := toRingCat J Osharp) ι).val.obj U) :
    K.chainXZeroIsoUnit.hom.val.app U
        ((K.coordKoszulD j (show (0 : ℤ) + 1 = 1 by norm_num)).val.app U
          (K.chainXOneIso.inv.val.app U e)) =
      (DCAG.SheafOfModules.coordExteriorFunctional j).dual U e := by
  rw [← SheafOfModules.comp_val_app_apply, ← SheafOfModules.comp_val_app_apply,
    SheafOfModules.hom_congr_app_apply
      (K.chainXOneIso_inv_comp_coordKoszulD_comp_chainXZeroIsoUnit j) U e,
    SheafOfModules.comp_val_app_apply, SheafOfModules.comp_val_app_apply,
    SheafOfModules.TensorExteriorSymmetricAlgebras.coordKoszulD_eq_koszulD,
    A.exteriorPieceZeroIsoUnit_koszulD_exteriorGenerator]

end DCAG.RegularSequence.KoszulChainData

end
