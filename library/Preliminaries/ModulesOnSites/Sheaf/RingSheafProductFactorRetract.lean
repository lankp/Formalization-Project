/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingSheafProductFactorRetract.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingSheafProductFactorOrthogonal

/-!
# A module over a factor is a summand of its tensor product with the factor
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite TensorProduct

universe v u w t

noncomputable section

namespace DCAG.SheafOfModules.RingSheafProductFactor

/-- For `f : A ⟶ N` and `g : N ⟶ A`, the endomorphism of `M` of `g ∘ f` is multiplication by
`g(f(1))`. -/
theorem leftUnitor_whiskerRight_apply_of_unit {A : Type w} [CommRing A]
    {N : ModuleCat.{w} A} (f : 𝟙_ (ModuleCat.{w} A) ⟶ N) (g : N ⟶ 𝟙_ (ModuleCat.{w} A))
    (M : ModuleCat.{w} A) (m : M) :
    (λ_ M).hom ((g ▷ M) ((f ▷ M) ((λ_ M).inv m))) = g (f (1 : A)) • m := by
  rw [ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply]

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {ι : Type t}
  {factor : ι → Sheaf J CommRingCat.{max u v}} {R : Sheaf J CommRingCat.{max u v}}
  (hp : ProductPresentation R factor)
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
  [HasWeakSheafify J AddCommGrpCat.{max u v}]

section Presheaf

variable [DecidableEq ι]

/-- A module `L` over a factor is a direct summand of the presheaf tensor product of the factor and
`L`. -/
def presheafRetractRestrictScalars (n : ι)
    (L : _root_.SheafOfModules.{max u v} (Tensor.ringSheaf (factor n))) :
    Retract ((_root_.SheafOfModules.restrictScalars (projRing hp n)).obj L).val
      ((factorModule hp n).val ⊗
        ((_root_.SheafOfModules.restrictScalars (projRing hp n)).obj L).val) where
  i := (λ_ _).inv ≫ (factorProjection hp n).val ▷ _
  r := (factorInclusion hp n).val ▷ _ ≫ (λ_ _).hom
  retract := by
    refine PresheafOfModules.hom_ext fun U ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    let : CommRing ↥((Tensor.ringSheaf R).obj.obj U) :=
      inferInstanceAs (CommRing ↥(R.obj.obj U))
    have h1 : (factorProjection hp n).val.app U (1 : ↥((Tensor.ringSheaf R).obj.obj U))
        = (1 : ↥((factor n).obj.obj U)) := map_one ((hp.π n).hom.app U).hom
    refine Eq.trans (leftUnitor_whiskerRight_apply_of_unit
      ((factorProjection hp n).val.app U) ((factorInclusion hp n).val.app U) _ x) ?_
    exact restrictScalars_smul_eq_self _ _
      ((hp.app_inclSection_self n U _).trans h1) x

end Presheaf

/-- A module `L` over a factor is a direct summand of the tensor product of the factor and `L`. -/
theorem nonempty_retract_sheafTensor_restrictScalars (n : ι)
    (L : _root_.SheafOfModules.{max u v} (Tensor.ringSheaf (factor n))) :
    Nonempty (Retract ((_root_.SheafOfModules.restrictScalars (projRing hp n)).obj L)
      (((Tensor.sheafTensor R).obj (factorModule hp n)).obj
        ((_root_.SheafOfModules.restrictScalars (projRing hp n)).obj L))) := by
  classical
  exact ⟨(Retract.ofIso (asIso ((Tensor.sheafificationForgetAdjunction R).counit.app
      ((_root_.SheafOfModules.restrictScalars (projRing hp n)).obj L))).symm).trans
    ((presheafRetractRestrictScalars hp n L).map (Tensor.sheafification R))⟩

/-- A module `L` over a factor is a direct summand of the tensor product of the factor and `L`, for
the monoidal structure. -/
theorem nonempty_retract_tensorObj_restrictScalars (n : ι)
    (L : _root_.SheafOfModules.{max u v} (Tensor.ringSheaf (factor n))) :
    letI := _root_.SheafOfModules.monoidalCategorySheafTensor R
    Nonempty (Retract ((_root_.SheafOfModules.restrictScalars (projRing hp n)).obj L)
      (factorModule hp n ⊗ (_root_.SheafOfModules.restrictScalars (projRing hp n)).obj L)) :=
  nonempty_retract_sheafTensor_restrictScalars hp n L

end DCAG.SheafOfModules.RingSheafProductFactor
