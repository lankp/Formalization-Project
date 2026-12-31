/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/TensorTotalShiftSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DiagonalMorphism
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluationMorphism
public import Preliminaries.CohomologyOnSites.TensorComplex.TotalComplexShift

/-!
# The total tensor product and the shift, on sections

Let `X` be a ringed site and let `A`, `Z` be complexes of `O`-modules.

## Main results

* `AlgebraicGeometry.RingedSite.tensorTotalShiftIso₂_tensorTotalSection`: the isomorphism
  `Tot(A ⊗ Z⟦k⟧) ≅ Tot(A ⊗ Z)⟦k⟧` takes `a ⊗ b` to `(-1)^(t * k) a ⊗ b` for `a` of degree `t`.
* `AlgebraicGeometry.RingedSite.tensorTotalSectionAt_eq_unit_ι`: the section `a ⊗ b` of the total
  complex as the image of the section of a summand of the presheaf tensor product.

## References

* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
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

/-- The value on a local section of a morphism of presheaves of modules scaled by a unit of `ℤ`.
Only the sign `-1` is ever used, and only through `Int.negOnePow`, which is valued in `ℤˣ`. -/
private lemma units_smul_app_apply
    {P Q : PresheafOfModules.{u} (ringSheaf X.O).obj} (u : ℤˣ)
    (φ : P ⟶ Q) (W : X.Cᵒᵖ) (x : P.obj W) :
    ((u • φ).app W) x = u • ((φ.app W) x) := by
  simp [Units.smul_def, PresheafOfModules.zsmul_app]

/-- The section `a ⊗ b` of `Tot(A ⊗ B)` is the image of the section `a ⊗ b` of the summand `Aᵗ ⊗ Bʳ`
of the presheaf tensor product. -/
lemma tensorTotalSectionAt_eq_unit_ι
    (A B : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (U : X.C) (t r c : ℤ)
    (h : t + r = c)
    (a : (A.X t).val.obj (op U)) (b : (B.X r).val.obj (op U)) :
    tensorTotalSectionAt X A B U t r c h a b =
      ((PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringSheaf X.O).obj)).unit.app
          ((HomologicalComplex.mapBifunctor (underlyingPresheafComplex X A)
            (underlyingPresheafComplex X B)
            (MonoidalCategory.curriedTensor
              (PresheafOfModules.{u} (ringSheaf X.O).obj))
            (ComplexShape.up ℤ)).X c)).app (op U)
        ((HomologicalComplex.ιMapBifunctor (underlyingPresheafComplex X A)
          (underlyingPresheafComplex X B)
          (MonoidalCategory.curriedTensor
            (PresheafOfModules.{u} (ringSheaf X.O).obj))
          (ComplexShape.up ℤ) t r c (by simpa using h)).app (op U)
            (a ⊗ₜ[(ringSheaf X.O).obj.obj (op U)] b)) :=
  rfl

/-- The isomorphism `Tot(A ⊗ Z⟦k⟧) ≅ Tot(A ⊗ Z)⟦k⟧` takes `a ⊗ b` to `(-1)^(t * k) a ⊗ b` for `a` of
degree `t`. -/
lemma tensorTotalShiftIso₂_tensorTotalSection
    (A Z : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (k : ℤ) (U : X.C) (t r : ℤ)
    (a : (A.X t).val.obj (op U))
    (b : ((Z⟦k⟧).X r).val.obj (op U)) :
    ((tensorTotalShiftIso₂ X A Z k).hom.f (t + r)).val.app (op U)
        (tensorTotalSection X A (Z⟦k⟧) U t r a b) =
      (t * k).negOnePow •
        tensorTotalSectionAt X A Z U t (r + k) (t + r + k) (by lia) a b := by
  have key : (((underlyingTensorShiftIso₂ X A Z k).hom.f (t + r)).app (op U))
      ((HomologicalComplex.ιMapBifunctor (underlyingPresheafComplex X A)
        (underlyingPresheafComplex X (Z⟦k⟧))
        (MonoidalCategory.curriedTensor
          (PresheafOfModules.{u} (ringSheaf X.O).obj))
        (ComplexShape.up ℤ) t r (t + r) rfl).app (op U)
          (a ⊗ₜ[(ringSheaf X.O).obj.obj (op U)] b)) =
      (t * k).negOnePow •
        ((HomologicalComplex.ιMapBifunctor (underlyingPresheafComplex X A)
          (underlyingPresheafComplex X Z)
          (MonoidalCategory.curriedTensor
            (PresheafOfModules.{u} (ringSheaf X.O).obj))
          (ComplexShape.up ℤ) t (r + k) (t + r + k) (by dsimp; lia)).app (op U)
            (a ⊗ₜ[(ringSheaf X.O).obj.obj (op U)] b)) := by
    refine Eq.trans
      (congrArg
        (fun z ↦ z.app (op U) (a ⊗ₜ[(ringSheaf X.O).obj.obj (op U)] b))
      (ι_underlyingTensorShiftIso₂_hom_f X A Z k t r)) ?_
    exact units_smul_app_apply X _ _ (op U) _
  rw [tensorTotalSection_eq_unit_ι, tensorTotalSectionAt_eq_unit_ι]
  refine Eq.trans (sheafification_map_unit_apply X
    ((underlyingTensorShiftIso₂ X A Z k).hom.f (t + r)) (op U) _) ?_
  rw [key, Units.smul_def]
  exact map_zsmul _ _ _

end AlgebraicGeometry.RingedSite

end
