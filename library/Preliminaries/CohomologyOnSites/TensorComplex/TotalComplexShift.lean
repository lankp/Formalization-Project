/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/TotalComplexShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Homology.BifunctorShift
public import Preliminaries.CohomologyOnSites.TensorComplex.TotalComplex
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor

/-!
# The total tensor product and the shift of the second factor

Let `(C, O)` be a ringed site and let `A`, `Z` be complexes of `O`-modules. For an integer `k` there
is an isomorphism `Tot(A ⊗_O Z⟦k⟧) ≅ Tot(A ⊗_O Z)⟦k⟧`, which is multiplication by `(-1)^(t * k)` on
the summand `A^t ⊗ Z^(r + k)`.

## Main definitions

* `AlgebraicGeometry.RingedSite.underlyingTensorShiftIso₂`: the isomorphism for the complexes of
  presheaf tensor products.
* `AlgebraicGeometry.RingedSite.tensorTotalShiftIso₂`: the isomorphism above.

## Main results

* `AlgebraicGeometry.RingedSite.ι_underlyingTensorShiftIso₂_hom_f`: the sign on a summand.

## References

* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms
  curriedTensorAdditive curriedTensorObjAdditive

variable (X : RingedSite.{u, u, u})

/-- The section `a ⊗ b` of `Tot(A ⊗_O B)` is the image under the unit of sheafification of the
section `a ⊗ b` of the total complex of the presheaf tensor products. -/
lemma tensorTotalSection_eq_unit_ι (A B : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (U : X.C) (t r : ℤ) (a : (A.X t).val.obj (op U)) (b : (B.X r).val.obj (op U)) :
    tensorTotalSection X A B U t r a b =
      ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf X.O).obj)).unit.app
        ((tensorTotalPresheaf X A B).X (t + r))).app (op U)
          ((ιTensorTotalPresheaf X A B t r (t + r) rfl).app (op U)
            (a ⊗ₜ[(ringSheaf X.O).obj.obj (op U)] b)) :=
  rfl

variable (A Z : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) (k : ℤ)

/-- The isomorphism from the total complex of the presheaf tensor products of `A` and `Z⟦k⟧` to the
one of the presheaves underlying `A` and the shift of the presheaves underlying `Z`. -/
def mapBifunctorUnderlyingShiftIso :
    tensorTotalPresheaf X A (Z⟦k⟧) ≅
      HomologicalComplex.mapBifunctor (underlyingPresheafComplex X A)
        ((underlyingPresheafComplex X Z)⟦k⟧)
        (MonoidalCategory.curriedTensor (PresheafOfModules.{u} (ringSheaf X.O).obj))
        (ComplexShape.up ℤ) :=
  HomologicalComplex₂.total.mapIso
    ((((MonoidalCategory.curriedTensor
        (PresheafOfModules.{u} (ringSheaf X.O).obj)).mapBifunctorHomologicalComplex _ _).obj
      (underlyingPresheafComplex X A)).mapIso
        (((SheafOfModules.forget (ringSheaf X.O)).mapCochainComplexShiftIso k).app Z))
    (ComplexShape.up ℤ)

/-- `mapBifunctorUnderlyingShiftIso` is induced by the identity of `A` and the isomorphism between
the presheaves underlying `Z⟦k⟧` and the shift of those underlying `Z`. -/
lemma mapBifunctorUnderlyingShiftIso_hom :
    (mapBifunctorUnderlyingShiftIso X A Z k).hom =
      HomologicalComplex.mapBifunctorMap (𝟙 (underlyingPresheafComplex X A))
        (((SheafOfModules.forget (ringSheaf X.O)).mapCochainComplexShiftIso k).app Z).hom
        (MonoidalCategory.curriedTensor (PresheafOfModules.{u} (ringSheaf X.O).obj))
        (ComplexShape.up ℤ) := by
  simp [mapBifunctorUnderlyingShiftIso, HomologicalComplex.mapBifunctorMap]

/-- The isomorphism between the total complex of the presheaf tensor products of `A` and `Z⟦k⟧` and
the shift by `k` of the one of `A` and `Z`. -/
def underlyingTensorShiftIso₂ :
    tensorTotalPresheaf X A (Z⟦k⟧) ≅ (tensorTotalPresheaf X A Z)⟦k⟧ :=
  mapBifunctorUnderlyingShiftIso X A Z k ≪≫
    CochainComplex.mapBifunctorShift₂Iso (underlyingPresheafComplex X A)
      (underlyingPresheafComplex X Z)
      (MonoidalCategory.curriedTensor (PresheafOfModules.{u} (ringSheaf X.O).obj)) k

/-- On the summand of index `(t, r)` the isomorphism `underlyingTensorShiftIso₂` is `(-1)^(t * k)`
times the inclusion of the summand of index `(t, r + k)`. -/
lemma ι_underlyingTensorShiftIso₂_hom_f (t r : ℤ) :
    ιTensorTotalPresheaf X A (Z⟦k⟧) t r (t + r) rfl ≫
        (underlyingTensorShiftIso₂ X A Z k).hom.f (t + r) =
      (t * k).negOnePow • ιTensorTotalPresheaf X A Z t (r + k) (t + r + k) (by lia) := by
  rw [underlyingTensorShiftIso₂]
  simp only [Iso.trans_hom, HomologicalComplex.comp_f, mapBifunctorUnderlyingShiftIso_hom]
  rw [HomologicalComplex.ι_mapBifunctorMap_assoc]
  dsimp only [CategoryTheory.Functor.comp_obj]
  rw [CochainComplex.ι_mapBifunctorShift₂Iso_hom_f _ _ _ _ t r (t + r) rfl (r + k)
    (t + r + k) rfl rfl]
  simp

/-- The isomorphism `Tot(A ⊗_O Z⟦k⟧) ≅ Tot(A ⊗_O Z)⟦k⟧`. -/
def tensorTotalShiftIso₂ : tensorTotal X A (Z⟦k⟧) ≅ (tensorTotal X A Z)⟦k⟧ :=
  ((PresheafOfModules.sheafification (𝟙 (ringSheaf X.O).obj)).mapHomologicalComplex
      (ComplexShape.up ℤ)).mapIso (underlyingTensorShiftIso₂ X A Z k) ≪≫
    ((PresheafOfModules.sheafification
      (𝟙 (ringSheaf X.O).obj)).mapCochainComplexShiftIso k).app _

end AlgebraicGeometry.RingedSite

end
