/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/KoszulAugmentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.SingleHomology
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerDegreeOne
import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.Divisors.RegularSequence.KoszulChainDataAlgebras

/-!
# The augmentation of the Koszul complex

Let `φ : F ⟶ O` be a morphism from a sheaf of modules to the sheaf of rings, with image the ideal
`I`. The homology in degree zero of the Koszul complex of `φ` is `O ⧸ I`. The augmentation to `O ⧸
I` in degree zero is a quasi-isomorphism if the homology vanishes in the other degrees.

## Main definitions

* `DCAG.RegularSequence.koszulQuotient`: the quotient `O ⧸ I`.
* `DCAG.RegularSequence.KoszulChainData.augmentation`: the augmentation.
* `DCAG.RegularSequence.KoszulChainData.homologyZeroIso`: the homology in degree zero is `O ⧸ I`.

## Main results

* `DCAG.RegularSequence.KoszulChainData.quasiIsoAt_augmentation_zero`
* `DCAG.RegularSequence.KoszulChainData.quasiIso_augmentation`

## References

* [Stacks Project, Tag 0622](https://stacks.math.columbia.edu/tag/0622)
* [Stacks Project, Tag 062K](https://stacks.math.columbia.edu/tag/062K)
* [Stacks Project, Tag 063C](https://stacks.math.columbia.edu/tag/063C)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite

universe v u w

namespace DCAG.RegularSequence

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasSheafify J AddCommGrpCat.{w}]
  {F : SheafOfModules.{w} (toRingCat J Osharp)}
  {A : SheafOfModules.TensorExteriorSymmetricAlgebras J F}

/-! ### The quotient by the image -/

section Quotient

variable (φ : F ⟶ SheafOfModules.unit (toRingCat J Osharp))

/-- The quotient of the sheaf of rings by the image of `φ`. -/
noncomputable abbrev koszulQuotient : SheafOfModules.{w} (toRingCat J Osharp) :=
  cokernel φ

/-- The quotient map onto `koszulQuotient φ`. -/
noncomputable abbrev koszulQuotientπ :
    SheafOfModules.unit (toRingCat J Osharp) ⟶ koszulQuotient φ :=
  cokernel.π φ

/-- The composite of `φ` with the quotient map is zero. -/
@[reassoc (attr := simp)]
theorem comp_koszulQuotientπ : φ ≫ koszulQuotientπ φ = 0 :=
  cokernel.condition φ

end Quotient

/-! ### The first differential -/

section DegreeOne

variable (A)

/-- The isomorphism `⋀⁰F ≅ O` maps `r • 1` to `r`. -/
theorem exteriorPieceZeroIsoUnit_smul_one_apply (U : Cᵒᵖ)
    (r : (toRingCat J Osharp).obj.obj U) :
    A.exteriorPieceZeroIsoUnit.hom.val.app U (r • A.exterior.one.eval U) = r := by
  have hr : A.exteriorPieceZeroIsoUnit.hom.val.app U
      (A.exteriorPieceZeroIsoUnit.inv.val.app U r) = r :=
    iso_hom_val_app_inv_val_app A.exteriorPieceZeroIsoUnit U r
  rw [A.exteriorPieceZeroIsoUnit_smul_one U _ r hr]
  exact hr

end DegreeOne

namespace KoszulChainData

variable {φ : F ⟶ SheafOfModules.unit (toRingCat J Osharp)} (K : KoszulChainData A φ)

/-- The first differential on `F ≅ ⋀¹F`, with values in `⋀⁰F ≅ O`, is `φ`. -/
theorem exteriorGenerator_comp_d_one :
    A.exteriorGenerator ≫ K.d 1 ≫ A.exteriorPieceZeroIsoUnit.hom = φ := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦
    ModuleCat.hom_ext (LinearMap.ext fun e ↦ ?_))
  exact (congrArg (A.exteriorPieceZeroIsoUnit.hom.val.app U) (K.d_exteriorGenerator U e)).trans
    (exteriorPieceZeroIsoUnit_smul_one_apply A U _)

/-- The first differential followed by `⋀⁰F ≅ O` is `⋀¹F ≅ F` followed by `φ`. -/
@[reassoc]
theorem d_one_comp_exteriorPieceZeroIsoUnit :
    K.d 1 ≫ A.exteriorPieceZeroIsoUnit.hom = A.exteriorGeneratorIso.inv ≫ φ := by
  refine Eq.symm (A.exteriorGeneratorIso.inv_comp_eq.2 ?_)
  rw [A.exteriorGeneratorIso_hom]
  exact K.exteriorGenerator_comp_d_one.symm

/-! ### The augmentation -/

/-- The term in degree zero of the Koszul complex is `O`. -/
noncomputable def chainXZeroIsoUnit :
    K.chain.X 0 ≅ SheafOfModules.unit (toRingCat J Osharp) :=
  eqToIso (K.chain_X 0) ≪≫ A.exteriorPieceZeroIsoUnit

/-- The term in degree one of the Koszul complex is `F`. -/
noncomputable def chainXOneIso : K.chain.X 1 ≅ F :=
  eqToIso (K.chain_X 1) ≪≫ A.exteriorGeneratorIso.symm

/-- The differential of the Koszul complex from degree one to zero, in terms of `K.d 1`. -/
theorem chain_d_one_zero :
    K.chain.d 1 0 = eqToHom (K.chain_X 1) ≫ K.d 1 ≫ eqToHom (K.chain_X 0).symm := by
  have h : eqToHom (K.chain_X 1).symm ≫ K.chain.d 1 0 ≫ eqToHom (K.chain_X 0) = K.d 1 :=
    K.chain_d 1
  rw [← h]
  simp

/-- The differential of the Koszul complex from degree one to zero is `φ`. -/
theorem chain_d_one_zero_comp_chainXZeroIsoUnit :
    K.chain.d 1 0 ≫ K.chainXZeroIsoUnit.hom = K.chainXOneIso.hom ≫ φ := by
  rw [chain_d_one_zero, chainXZeroIsoUnit, chainXOneIso]
  simp [K.d_one_comp_exteriorPieceZeroIsoUnit]

/-- The component of the augmentation in degree zero. -/
noncomputable def augmentationZero : K.chain.X 0 ⟶ koszulQuotient φ :=
  K.chainXZeroIsoUnit.hom ≫ koszulQuotientπ φ

/-- The composite of the first differential and the augmentation is zero. -/
theorem d_comp_augmentationZero (i : ℤ) (hi : (ComplexShape.down ℤ).Rel i 0) :
    K.chain.d i 0 ≫ K.augmentationZero = 0 := by
  have hi' : (0 : ℤ) + 1 = i := hi
  obtain rfl : i = 1 := by lia
  rw [augmentationZero, ← Category.assoc, chain_d_one_zero_comp_chainXZeroIsoUnit,
    Category.assoc, comp_koszulQuotientπ, comp_zero]

/-- The augmentation of the Koszul complex, a morphism to the quotient `O ⧸ I` in degree zero. -/
noncomputable def augmentation :
    K.chain ⟶ (HomologicalComplex.single (SheafOfModules.{w} (toRingCat J Osharp))
      (ComplexShape.down ℤ) 0).obj (koszulQuotient φ) :=
  HomologicalComplex.mkHomToSingle K.augmentationZero K.d_comp_augmentationZero

/-- The component of the augmentation in degree zero is the quotient map. -/
theorem augmentation_f_zero :
    K.augmentation.f 0 = K.augmentationZero ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 (koszulQuotient φ)).inv :=
  HomologicalComplex.mkHomToSingle_f _ _

/-! ### The homology in degree zero -/

section Homology

/-- The degree after `0` is `-1`. -/
theorem down_next_zero : (ComplexShape.down ℤ).next 0 = -1 :=
  (ComplexShape.down ℤ).next_eq' (show (-1 : ℤ) + 1 = 0 by ring)

/-- The degree before `0` is `1`. -/
theorem down_prev_zero : (ComplexShape.down ℤ).prev 0 = 1 :=
  (ComplexShape.down ℤ).prev_eq' (show (0 : ℤ) + 1 = 1 by ring)

/-- The differential of the Koszul complex from degree `0` to `-1` is zero. -/
theorem chain_d_zero_neg_one : K.chain.d 0 (-1) = 0 :=
  (K.isZero_chain_X_of_neg (show (-1 : ℤ) < 0 by norm_num)).eq_zero_of_tgt _

/-- The homology in degree zero of the Koszul complex is the cokernel of the differential, as
opcycles. -/
noncomputable def isoHomologyιZero : K.chain.homology 0 ≅ K.chain.opcycles 0 :=
  K.chain.isoHomologyι 0 (-1) down_next_zero K.chain_d_zero_neg_one

/-- The isomorphism `isoHomologyιZero` is the canonical map from the homology to the opcycles. -/
@[simp]
theorem isoHomologyιZero_hom : K.isoHomologyιZero.hom = K.chain.homologyι 0 := rfl

/-- The opcycles in degree zero of the Koszul complex are the cokernel of the first differential. -/
noncomputable def opcyclesZeroIsoCokernel :
    K.chain.opcycles 0 ≅ cokernel (K.chain.d 1 0) where
  hom := K.chain.descOpcycles (cokernel.π (K.chain.d 1 0)) 1 down_prev_zero
    (cokernel.condition (K.chain.d 1 0))
  inv := cokernel.desc (K.chain.d 1 0) (K.chain.pOpcycles 0) (K.chain.d_pOpcycles 1 0)
  hom_inv_id := by
    rw [← cancel_epi (K.chain.pOpcycles 0)]
    simp
  inv_hom_id := by
    rw [← cancel_epi (cokernel.π (K.chain.d 1 0))]
    simp

/-- The isomorphism `opcyclesZeroIsoCokernel` is compatible with the projections. -/
@[reassoc]
theorem pOpcycles_opcyclesZeroIsoCokernel_hom :
    K.chain.pOpcycles 0 ≫ K.opcyclesZeroIsoCokernel.hom = cokernel.π (K.chain.d 1 0) :=
  K.chain.p_descOpcycles (cokernel.π (K.chain.d 1 0)) 1 down_prev_zero
    (cokernel.condition (K.chain.d 1 0))

/-- The homology in degree zero of the Koszul complex of `φ` is the quotient by the image of `φ`. -/
noncomputable def homologyZeroIso : K.chain.homology 0 ≅ koszulQuotient φ :=
  K.isoHomologyιZero ≪≫ K.opcyclesZeroIsoCokernel ≪≫
    cokernel.mapIso (K.chain.d 1 0) φ K.chainXOneIso K.chainXZeroIsoUnit
      K.chain_d_one_zero_comp_chainXZeroIsoUnit

/-- The isomorphism `homologyZeroIso` is compatible with the augmentation. -/
theorem pOpcycles_homologyZeroIso :
    K.chain.pOpcycles 0 ≫ K.isoHomologyιZero.inv ≫ K.homologyZeroIso.hom =
      K.augmentationZero := by
  rw [homologyZeroIso]
  simp only [Iso.trans_hom, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, pOpcycles_opcyclesZeroIsoCokernel_hom]
  simp [cokernel.map, augmentationZero]

end Homology

/-! ### The augmentation is a quasi-isomorphism -/

section QuasiIso

/-- For a complex concentrated in degree zero, the isomorphism of its homology with its term factors
through the opcycles. -/
private theorem singleObj_pOpcycles_fac (Q : SheafOfModules.{w} (toRingCat J Osharp))
    (hLd : ((HomologicalComplex.single (SheafOfModules.{w} (toRingCat J Osharp))
      (ComplexShape.down ℤ) 0).obj Q).d 0 (-1) = 0) :
    ((HomologicalComplex.single (SheafOfModules.{w} (toRingCat J Osharp))
          (ComplexShape.down ℤ) 0).obj Q).pOpcycles 0 ≫
        (((HomologicalComplex.single (SheafOfModules.{w} (toRingCat J Osharp))
            (ComplexShape.down ℤ) 0).obj Q).isoHomologyι 0 (-1) down_next_zero hLd).inv ≫
          (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℤ) 0 Q).hom =
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 Q).hom := by
  have h1 : (((HomologicalComplex.single (SheafOfModules.{w} (toRingCat J Osharp))
          (ComplexShape.down ℤ) 0).obj Q).isoHomologyι 0 (-1) down_next_zero hLd).inv ≫
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℤ) 0 Q).hom =
      (HomologicalComplex.singleObjOpcyclesSelfIso (ComplexShape.down ℤ) 0 Q).inv := by
    rw [Iso.inv_comp_eq, HomologicalComplex.isoHomologyι_hom,
      HomologicalComplex.homologyι_singleObjOpcyclesSelfIso_inv]
  rw [h1, ← cancel_mono (HomologicalComplex.singleObjOpcyclesSelfIso
    (ComplexShape.down ℤ) 0 Q).hom]
  simp [HomologicalComplex.singleObjOpcyclesSelfIso_hom]

/-- The augmentation is a quasi-isomorphism in degree zero. -/
@[sga "3 III 4.6.1" "more general"]
theorem quasiIsoAt_augmentation_zero : QuasiIsoAt K.augmentation 0 := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hLd : ((HomologicalComplex.single (SheafOfModules.{w} (toRingCat J Osharp))
      (ComplexShape.down ℤ) 0).obj (koszulQuotient φ)).d 0 (-1) = 0 := by simp
  have hmap : HomologicalComplex.homologyMap K.augmentation 0 ≫
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℤ) 0
        (koszulQuotient φ)).hom = K.homologyZeroIso.hom := by
    rw [← cancel_epi K.isoHomologyιZero.inv, ← cancel_epi (K.chain.pOpcycles 0),
      K.pOpcycles_homologyZeroIso]
    have hnat : K.isoHomologyιZero.inv ≫ HomologicalComplex.homologyMap K.augmentation 0 =
        HomologicalComplex.opcyclesMap K.augmentation 0 ≫
          (((HomologicalComplex.single (SheafOfModules.{w} (toRingCat J Osharp))
            (ComplexShape.down ℤ) 0).obj (koszulQuotient φ)).isoHomologyι 0 (-1)
              down_next_zero hLd).inv := by
      rw [← cancel_mono (((HomologicalComplex.single
        (SheafOfModules.{w} (toRingCat J Osharp)) (ComplexShape.down ℤ) 0).obj
          (koszulQuotient φ)).isoHomologyι 0 (-1) down_next_zero hLd).hom,
        Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        ← cancel_epi K.isoHomologyιZero.hom, Iso.hom_inv_id_assoc]
      exact HomologicalComplex.homologyι_naturality K.augmentation 0
    rw [← Category.assoc K.isoHomologyιZero.inv, hnat, Category.assoc,
      ← Category.assoc (K.chain.pOpcycles 0), HomologicalComplex.p_opcyclesMap,
      Category.assoc, singleObj_pOpcycles_fac (koszulQuotient φ) hLd,
      augmentation_f_zero, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hiso : IsIso (HomologicalComplex.homologyMap K.augmentation 0 ≫
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℤ) 0
        (koszulQuotient φ)).hom) := by
    rw [hmap]; infer_instance
  exact IsIso.of_isIso_comp_right (HomologicalComplex.homologyMap K.augmentation 0)
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℤ) 0
      (koszulQuotient φ)).hom

/-- If the homology of the Koszul complex vanishes in nonzero degrees, then the augmentation is a
quasi-isomorphism. -/
@[sga "3 III 4.6.1" "(f)"]
theorem quasiIso_augmentation (h : ∀ n : ℤ, n ≠ 0 → IsZero (K.chain.homology n)) :
    QuasiIso K.augmentation := by
  rw [quasiIso_iff]
  intro n
  by_cases hn : n = 0
  · subst hn
    exact K.quasiIsoAt_augmentation_zero
  · rw [quasiIsoAt_iff_isIso_homologyMap]
    have hz : IsZero (((HomologicalComplex.single (SheafOfModules.{w} (toRingCat J Osharp))
        (ComplexShape.down ℤ) 0).obj (koszulQuotient φ)).homology n) :=
      HomologicalComplex.isZero_single_obj_homology (ComplexShape.down ℤ) 0
        (koszulQuotient φ) n hn
    exact ⟨0, (h n hn).eq_of_src _ _, hz.eq_of_src _ _⟩

end QuasiIso

end KoszulChainData

/-! ### The Koszul complex of a sequence of sections -/

section Algebras

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}} {r : ℕ}
  (φ : koszulFreeSheaf Osharp r ⟶
    SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X) Osharp))

/-- The augmentation of the Koszul complex of a morphism from a finite free sheaf on a space. -/
noncomputable def koszulAugmentation :
    (koszulChainData φ).chain ⟶
      (HomologicalComplex.single
        (SheafOfModules.{u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp))
        (ComplexShape.down ℤ) 0).obj (koszulQuotient φ) :=
  (koszulChainData φ).augmentation

end Algebras

end DCAG.RegularSequence

end
