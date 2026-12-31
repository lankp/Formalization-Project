/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/TensorHomInterchangeUnitSource.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.TensorTotalReindexSections

/-!
# The interchange morphism for the structure sheaf in one degree

Let `X` be a ringed site, let `A`, `I` be complexes of `O`-modules, and let `E` be a complex which
is `O` in degree `k` and zero in the others. The interchange morphism
`Tot(A ⊗ SheafHom(E, I)) ⟶ SheafHom(E, Tot(A ⊗ I))` is an isomorphism.

## Main results

* `AlgebraicGeometry.RingedSite.tensorHomInterchange_comp_homUnitReindexIso`: under
  `SheafHom(E, I) ≅ Iᵏ⁺*`, the interchange morphism is the isomorphism of `Tot(A ⊗ -)` with the
  reindexing by `k`.
* `AlgebraicGeometry.RingedSite.isIso_tensorHomInterchange_of_unit`: the interchange morphism is an
  isomorphism.

## References

* [Stacks Project, Tag 0BYR](https://stacks.math.columbia.edu/tag/0BYR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms
  curriedTensorAdditive curriedTensorObjAdditive

variable (X : RingedSite.{u, u, u})

variable {E F : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}

/-- The isomorphism `SheafHom(E, F)ⁿ ≅ Fᵏ⁺ⁿ` is the evaluation at the section `1` of `Eᵏ ≅ O`. -/
lemma homUnitEvaluation_val_app (k n : ℤ)
    (e : E.X k ≅ SheafOfModules.unit (ringSheaf X.O))
    (U : X.C) (s : ((sheafHomComplex X E F).obj.X n).val.obj (op U)) :
    (homUnitEvaluation X (F := F) k n e).val.app (op U) s =
      applyHomSection X (sheafHomComplex X E F) U n k (k + n) rfl s
        (e.inv.val.app (op U) (1 : (ringSheaf X.O).obj.obj (op U))) :=
  rfl

/-- The isomorphism `SheafHom(E, F) ≅ Fᵏ⁺*` in degree `n`. -/
lemma homUnitReindexIso_hom_f (k n : ℤ)
    (e : E.X k ≅ SheafOfModules.unit (ringSheaf X.O))
    (hE : ∀ p, p ≠ k → IsZero (E.X p)) :
    (homUnitReindexIso X (F := F) k e hE).hom.f n = homUnitEvaluation X (F := F) k n e :=
  rfl

/-- Let `E` be `O` in degree `k` and zero in the others. Under `SheafHom(E, I) ≅ Iᵏ⁺*`, the
interchange morphism is the isomorphism `Tot(A ⊗ Iᵏ⁺*) ≅ Tot(A ⊗ I)ᵏ⁺*`. -/
theorem tensorHomInterchange_comp_homUnitReindexIso
    (A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (k : ℤ) (e : E.X k ≅ SheafOfModules.unit (ringSheaf X.O))
    (hE : ∀ p, p ≠ k → IsZero (E.X p)) :
    tensorHomInterchange X A I E ≫ (homUnitReindexIso X k e hE).hom =
      (tensorTotalMapIso₂ X A (homUnitReindexIso X (F := I) k e hE)).hom ≫
        (tensorTotalReindexIso₂ X A I k).hom := by
  refine tensorTotal_hom_ext X fun U t r a φ ↦ ?_
  rw [HomologicalComplex.comp_f, comp_val_app_apply, homUnitReindexIso_hom_f,
    homUnitEvaluation_val_app,
    tensorHomInterchange_applyHomSection X A I E U t r k (k + r) (k + (t + r)) rfl (by lia)
      a φ _, ← homUnitEvaluation_val_app]
  rw [HomologicalComplex.comp_f, comp_val_app_apply, tensorTotalMapIso₂_hom,
    tensorTotalMap_tensorTotalSection, HomologicalComplex.id_f, SheafOfModules.id_val,
    PresheafOfModules.id_app, tensorTotalReindexIso₂_tensorTotalSection,
    homUnitReindexIso_hom_f]
  rfl

/-- The interchange morphism is an isomorphism for a complex which is `O` in degree `k` and zero in
the others. -/
theorem isIso_tensorHomInterchange_of_unit
    (A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (k : ℤ) (e : E.X k ≅ SheafOfModules.unit (ringSheaf X.O))
    (hE : ∀ p, p ≠ k → IsZero (E.X p)) :
    IsIso (tensorHomInterchange X A I E) := by
  have h : tensorHomInterchange X A I E =
      (tensorTotalMapIso₂ X A (homUnitReindexIso X (F := I) k e hE)).hom ≫
        (tensorTotalReindexIso₂ X A I k).hom ≫ (homUnitReindexIso X k e hE).inv := by
    rw [← Category.assoc, ← tensorHomInterchange_comp_homUnitReindexIso, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [h]
  infer_instance

/-- The interchange morphism is a quasi-isomorphism for a complex which is `O` in degree `k` and
zero in the others. -/
theorem tensorHomInterchange_quasiIso_of_unit
    (A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (k : ℤ) (e : E.X k ≅ SheafOfModules.unit (ringSheaf X.O))
    (hE : ∀ p, p ≠ k → IsZero (E.X p)) :
    QuasiIso (tensorHomInterchange X A I E) := by
  have := isIso_tensorHomInterchange_of_unit X A I k e hE
  infer_instance

end AlgebraicGeometry.RingedSite

end
