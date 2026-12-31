/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/TensorTotalReindexSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexHomotopy
public import Preliminaries.CohomologyOnSites.InternalHom.TensorHomInterchangeQuasiIso
public import Preliminaries.CohomologyOnSites.InternalHom.TensorTotalShiftSections

/-!
# The total tensor product and the reindexing of the second factor

Let `X` be a ringed site, let `A`, `Z` be complexes of `O`-modules and let `k` be an integer. The
complex `Zᵏ⁺*` has the terms and the differentials of `Z`, without a sign.

## Main definitions

* `AlgebraicGeometry.RingedSite.tensorTotalMapIso₂`: the isomorphism `Tot(A ⊗ B) ≅ Tot(A ⊗ B')` for
  `B ≅ B'`.
* `AlgebraicGeometry.RingedSite.tensorTotalReindexIso₂`: the isomorphism
  `Tot(A ⊗ Zᵏ⁺*) ≅ Tot(A ⊗ Z)ᵏ⁺*`.

## Main results

* `AlgebraicGeometry.RingedSite.tensorTotalReindexIso₂_tensorTotalSection`: it takes `a ⊗ b` to
  `a ⊗ b`.

## References

* [Stacks Project, Tag 0BYR](https://stacks.math.columbia.edu/tag/0BYR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms
  curriedTensorAdditive curriedTensorObjAdditive

variable (X : RingedSite.{u, u, u})

/-- The isomorphism `Tot(A ⊗ B) ≅ Tot(A ⊗ B')` for `B ≅ B'`. -/
@[simps]
def tensorTotalMapIso₂
    (A : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    {B B' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (e : B ≅ B') :
    tensorTotal X A B ≅ tensorTotal X A B' where
  hom := tensorTotalMap X (𝟙 A) e.hom
  inv := tensorTotalMap X (𝟙 A) e.inv
  hom_inv_id := by
    rw [tensorTotalMap_comp, e.hom_inv_id, Category.comp_id, tensorTotalMap_id]
  inv_hom_id := by
    rw [tensorTotalMap_comp, e.inv_hom_id, Category.comp_id, tensorTotalMap_id]

/-- The isomorphism `Tot(A ⊗ Zᵏ⁺*) ≅ Tot(A ⊗ Z)ᵏ⁺*`. -/
def tensorTotalReindexIso₂
    (A Z : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (k : ℤ) :
    tensorTotal X A (CochainComplex.reindexBy Z k) ≅
      CochainComplex.reindexBy (tensorTotal X A Z) k :=
  tensorTotalMapIso₂ X A (CochainComplex.reindexByIsoShift Z k) ≪≫
    tensorTotalShiftIso₂ X A Z k ≪≫
    (CochainComplex.reindexByIsoShift (tensorTotal X A Z) k).symm

/-- The isomorphism `Tot(A ⊗ Zᵏ⁺*) ≅ Tot(A ⊗ Z)ᵏ⁺*` takes `a ⊗ b` to `a ⊗ b`, without a sign. -/
lemma tensorTotalReindexIso₂_tensorTotalSection
    (A Z : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (k : ℤ) (U : X.C) (t r : ℤ)
    (a : (A.X t).val.obj (op U))
    (b : ((CochainComplex.reindexBy Z k).X r).val.obj (op U)) :
    ((tensorTotalReindexIso₂ X A Z k).hom.f (t + r)).val.app (op U)
        (tensorTotalSection X A (CochainComplex.reindexBy Z k) U t r a b) =
      tensorTotalSectionAt X A Z U t (k + r) (k + (t + r)) (by lia) a b := by
  have hs : (k * (t + r)).negOnePow * (t * k).negOnePow * (k * r).negOnePow = 1 := by
    rw [mul_assoc, mul_comm ((t * k).negOnePow),
      CochainComplex.negOnePow_shift_summand_cancel, Int.units_mul_self]
  rw [tensorTotalReindexIso₂, Iso.trans_hom, Iso.trans_hom, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f, comp_val_app_apply, comp_val_app_apply, tensorTotalMapIso₂_hom,
    tensorTotalMap_tensorTotalSection, tensorTotalShiftIso₂_tensorTotalSection,
    Iso.symm_hom, CochainComplex.reindexByIsoShift_inv_f, units_zsmul_val_app_apply,
    HomologicalComplex.id_f, SheafOfModules.id_val, PresheafOfModules.id_app,
    CochainComplex.reindexByIsoShift_hom_f, units_zsmul_val_app_apply,
    tensorTotalSectionAt_units_smul_right,
    tensorTotalSectionAt_congr_right X U t (r + k) (k + r) (t + r + k) (by lia) (by lia)
      (by lia)]
  simp only [Units.smul_def, map_zsmul]
  rw [tensorTotalSectionAt_XIsoOfEq_inv, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
    hs, Units.val_one, one_smul]
  rfl

end AlgebraicGeometry.RingedSite

end
