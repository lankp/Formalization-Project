/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafifyUnitIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

/-!
# Sheafification of a presheaf of modules that is a sheaf
-/

@[expose] public section

open CategoryTheory Limits

universe v u t

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{t}} {R : Sheaf J RingCat.{t}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{t}] [HasWeakSheafify J AddCommGrpCat.{t}]
  (M : PresheafOfModules.{t} R₀)

/-- If `M` is a sheaf, then the morphism of abelian presheaves from `M` to its sheafification is an
isomorphism. -/
theorem isIso_toPresheaf_map_unit_app (hM : Presheaf.IsSheaf J M.presheaf) :
    IsIso ((toPresheaf R₀).map ((sheafificationAdjunction α).unit.app M)) := by
  have : IsIso (CategoryTheory.toSheafify J M.presheaf) :=
    CategoryTheory.isIso_toSheafify J hM
  change IsIso (CategoryTheory.toSheafify J M.presheaf)
  infer_instance

/-- If `M` is a sheaf, then its sections over `U` map bijectively to those of its sheafification. -/
theorem bijective_unit_app_app_of_isSheaf (hM : Presheaf.IsSheaf J M.presheaf) (U : Cᵒᵖ) :
    Function.Bijective (((sheafificationAdjunction α).unit.app M).app U).hom := by
  have := isIso_toPresheaf_map_unit_app α M hM
  exact ConcreteCategory.bijective_of_isIso
    (((toPresheaf R₀).map ((sheafificationAdjunction α).unit.app M)).app U)

/-- If `M` is a sheaf, then its sections over `U` are those of its sheafification. -/
noncomputable def unitAppEquiv (hM : Presheaf.IsSheaf J M.presheaf) (U : Cᵒᵖ) :
    M.obj U ≃ₗ[R₀.obj U]
      ((SheafOfModules.forget R ⋙ restrictScalars α).obj
        ((sheafification α).obj M)).obj U :=
  LinearEquiv.ofBijective (((sheafificationAdjunction α).unit.app M).app U).hom
    (bijective_unit_app_app_of_isSheaf α M hM U)

/-- `unitAppEquiv` is the unit of the sheafification. -/
@[simp]
theorem unitAppEquiv_apply (hM : Presheaf.IsSheaf J M.presheaf) (U : Cᵒᵖ) (x : M.obj U) :
    unitAppEquiv α M hM U x = Hom.app ((sheafificationAdjunction α).unit.app M) U x :=
  rfl

end PresheafOfModules
