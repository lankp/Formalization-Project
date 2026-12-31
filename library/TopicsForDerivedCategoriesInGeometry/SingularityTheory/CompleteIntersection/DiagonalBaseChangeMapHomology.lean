/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBaseChangeConormal
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBaseChangeMap

/-!
# The morphism $\mathcal T_{R/A} \to \mathcal T_{R/A'}$ on cohomology in degrees zero and minus one

Let `g : P.Hom P'` be a morphism of extensions `A → A'` of `R`, with kernels `I` and `J` of
`A → R` and `A' → R`.  The morphism $\mathcal T_{R/A} \to \mathcal T_{R/A'}$ of `D(R ⊗[k] R)`
induces the identity on $H^0 \cong R$ and the natural map $\pi : I / I^2 \to J / J^2$ on
$H^{-1}$ ([Lan26l, proof of Lemma 4.4]).

## Main results

* `DCAG.CompleteIntersection.homologyFunctor_map_diagonalBaseChangeMap_zero`: the
  morphism induces the identity on $H^0 \cong R$.
* `DCAG.CompleteIntersection.homologyFunctor_map_diagonalBaseChangeMap_negOne`: the
  morphism induces $\pi$ on $H^{-1}$.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Lemma 4.4.
-/

public section

open CategoryTheory

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

open ModuleCat

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {P P' : Algebra.Extension.{u} k R} (g : P.Hom P')

/-! ### Degree zero -/

/-- The multiplication maps `(R ⊗[k] R) ⊗[A ⊗[k] A] A ⟶ R` for `A` and `A'` are compatible
with `A → A'`. -/
lemma extendScalarsCompMap_comp_extendScalarsDiagonalModuleHom :
    extendScalarsCompMap (extensionTensorMap P) (extensionTensorMap P')
        (Algebra.TensorProduct.map g.toAlgHom g.toAlgHom).toRingHom
        (extensionTensorMap_comp_map g) (diagonalModuleMap g.toAlgHom) ≫
      extendScalarsDiagonalModuleHom P' = extendScalarsDiagonalModuleHom P := by
  refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
  induction z using ExtendScalars.induction_on with
  | mk w a =>
    refine (congrArg (extendScalarsDiagonalModuleHom P').hom
      (extendScalarsCompMap_mk _ _ _ (extensionTensorMap_comp_map g) _ w a)).trans
        ((extendScalarsDiagonalModuleHom_mk P' w _).trans
          ((congrArg (fun r : R ↦ w • (diagonalModuleEquiv k R).symm r) ?_).trans
            (extendScalarsDiagonalModuleHom_mk P w a).symm))
    exact (g.algebraMap_toRingHom _).trans (Algebra.algebraMap_self_apply _)
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable [Module.Projective k P.Ring] [Module.Projective k P'.Ring]

/-- The augmentations of the tensored bar complexes to `R` are compatible with `A → A'`. -/
lemma homologyMap_diagonalBaseChangeBarComplexMap_zero :
    HomologicalComplex.homologyMap (diagonalBaseChangeBarComplexMap g) 0 ≫
        (diagonalBarResolution k P'.Ring).homologyZeroToObj
          (extendScalars.{u, u, u} (extensionTensorMap P')) ≫
        extendScalarsDiagonalModuleHom P' =
      (diagonalBarResolution k P.Ring).homologyZeroToObj
          (extendScalars.{u, u, u} (extensionTensorMap P)) ≫
        extendScalarsDiagonalModuleHom P := by
  have nat := extendScalarsCompMap_naturality (extensionTensorMap P) (extensionTensorMap P')
    (Algebra.TensorProduct.map g.toAlgHom g.toAlgHom).toRingHom (extensionTensorMap_comp_map g)
    ((diagonalBarResolutionMap g.toAlgHom).f 0) (diagonalModuleMap g.toAlgHom)
    ((diagonalBarResolution k P.Ring).π.f 0) ((diagonalBarResolution k P'.Ring).π.f 0)
    (by
      rw [diagonalBarResolution_π, diagonalBarResolution_π, barResolutionAugmentation_f_zero,
        barResolutionAugmentation_f_zero, diagonalBarResolutionMap_f, ← diagonalBarObjMap_zero]
      exact diagonalBarObjMap_comp_map_barD g.toAlgHom 0)
  rw [← diagonalBaseChangeBarComplexMap_f] at nat
  rw [← cancel_epi (HomologicalComplex.homologyπ _ 0),
    HomologicalComplex.homologyπ_naturality_assoc,
    ProjectiveResolution.homologyπ_comp_homologyZeroToObj_assoc,
    ProjectiveResolution.homologyπ_comp_homologyZeroToObj_assoc]
  exact (congrArg (HomologicalComplex.cyclesMap (diagonalBaseChangeBarComplexMap g) 0 ≫ ·)
    (Category.assoc _ _ _)).trans
      ((HomologicalComplex.cyclesMap_i_assoc (diagonalBaseChangeBarComplexMap g) 0 _).trans
        ((congrArg (HomologicalComplex.iCycles _ 0 ≫ ·)
          (((reassoc_of% nat) (extendScalarsDiagonalModuleHom P')).trans (congrArg (_ ≫ ·)
            (extendScalarsCompMap_comp_extendScalarsDiagonalModuleHom g)))).trans
          (Category.assoc _ _ _).symm))

/-- **Lemma 4.4** (`lem:theta_functorial`), a step of the proof: the morphism
$\mathcal T_{R/A} \to \mathcal T_{R/A'}$ induces the identity on $H^0 \cong R$. -/
lemma homologyFunctor_map_diagonalBaseChangeMap_zero :
    (DerivedCategory.homologyFunctor _ 0).map (diagonalBaseChangeMap g) ≫
        (diagonalBaseChangeHomologyZeroIso P').hom =
      (diagonalBaseChangeHomologyZeroIso P).hom := by
  rw [diagonalBaseChangeHomologyZeroIso_hom, diagonalBaseChangeHomologyZeroIso_hom]
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (homologyFunctor_map_diagonalBaseChangeMap g 0))).trans
      ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (homologyMap_diagonalBaseChangeBarComplexMap_zero g)))

/-! ### Degree minus one -/

/-- The morphism of tensored bar complexes sends the class of $1 \otimes i \otimes 1$ to the
class of $1 \otimes g(i) \otimes 1$. -/
lemma homologyMap_conormalHomologyClass (i : P.ker) :
    HomologicalComplex.homologyMap (diagonalBaseChangeBarComplexMap g) 1
        (conormalHomologyClass P i) =
      conormalHomologyClass P'
        ⟨g.toAlgHom i, RingHom.mem_ker.2 (algebraMap_toAlgHom_eq_zero_of_mem_ker g i)⟩ := by
  have h : (diagonalBaseChangeBarComplexMap g).f 1 (conormalCycleKer P i).1 =
      conormalCycle P' (g.toAlgHom i) := by
    rw [coe_conormalCycleKer]
    exact diagonalBaseChangeBarComplexMap_f_one_conormalCycle g i
  rw [conormalHomologyClass_eq, conormalHomologyClass_eq]
  exact (HomologicalComplex.homologyMap_moduleCatHomologyClass 2 1 0 (by simp) (by simp)
    (diagonalBaseChangeBarComplexMap g) (conormalCycleKer P i)
    ((congrArg ((diagonalBaseChangeBarComplex P').d 1 0).hom h).trans
      (d_conormalCycle_eq_zero P' _ (algebraMap_toAlgHom_eq_zero_of_mem_ker g i)))).trans
    (congrArg ((diagonalBaseChangeBarComplex P').moduleCatHomologyClass 2 1 0 (by simp) (by simp))
      (Subtype.ext (h.trans (coe_conormalCycleKer P' ⟨g.toAlgHom i,
        RingHom.mem_ker.2 (algebraMap_toAlgHom_eq_zero_of_mem_ker g i)⟩).symm)))

/-- The maps `[i] ↦ [1 ⊗ i ⊗ 1]` are compatible with `A → A'`. -/
lemma cotangentToHomology_comp_homologyMap :
    cotangentToHomology P ≫
        HomologicalComplex.homologyMap (diagonalBaseChangeBarComplexMap g) 1 =
      (restrictScalars.{u, u, u} (Algebra.TensorProduct.lmul' k (S := R)).toRingHom).map
          (ModuleCat.ofHom (Algebra.Extension.Cotangent.map g)) ≫
        cotangentToHomology P' := by
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
  obtain ⟨i, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective c
  exact (congrArg (HomologicalComplex.homologyMap (diagonalBaseChangeBarComplexMap g) 1).hom
    (cotangentToHomology_mk P i)).trans ((homologyMap_conormalHomologyClass g i).trans
      ((cotangentToHomology_mk P' _).symm.trans
        (congrArg (cotangentToHomology P').hom (Algebra.Extension.Cotangent.map_mk g i).symm)))

variable [Module.Projective k R]

/-- **Remark 4.3** (`rmk:bar_notation`), naturality in degree minus one, a step of the proof of
Lemma 4.4 (`lem:theta_functorial`): the morphism $\mathcal T_{R/A} \to \mathcal T_{R/A'}$ of a
morphism of extensions `A → A'` of `R` induces the natural map $I / I^2 \to J / J^2$ on $H^{-1}$.

Source statement: "The identifications in degree minus one are initially of $A$-modules, and are
natural for morphisms of surjections." -/
@[paper Lan26l "rmk:bar_notation" "(naturality in degree minus one)"]
theorem homologyFunctor_map_diagonalBaseChangeMap_negOne :
    (DerivedCategory.homologyFunctor _ (-1)).map (diagonalBaseChangeMap g) ≫
        (diagonalBaseChangeHomologyNegOneIso P').hom =
      (diagonalBaseChangeHomologyNegOneIso P).hom ≫
        (restrictScalars.{u, u, u} (Algebra.TensorProduct.lmul' k (S := R)).toRingHom).map
          (ModuleCat.ofHom (Algebra.Extension.Cotangent.map g)) := by
  rw [← cancel_mono (cotangentToHomology P'), Category.assoc, Category.assoc,
    diagonalBaseChangeHomologyNegOneIso_hom_comp_cotangentToHomology,
    ← cotangentToHomology_comp_homologyMap]
  exact (homologyFunctor_map_diagonalBaseChangeMap g 1).trans
    ((congrArg (· ≫ HomologicalComplex.homologyMap (diagonalBaseChangeBarComplexMap g) 1)
      (diagonalBaseChangeHomologyNegOneIso_hom_comp_cotangentToHomology P).symm).trans
      (Category.assoc _ _ _))

end DCAG.CompleteIntersection
