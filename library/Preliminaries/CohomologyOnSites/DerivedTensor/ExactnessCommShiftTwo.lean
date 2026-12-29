/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/ExactnessCommShiftTwo.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorCommShiftTwo
public import Mathlib.CategoryTheory.Localization.Bifunctor
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.CategoryTheory.Shift.Localization
public import Preliminaries.Categories.Shift.CommShiftTwoPostcomp
public import Preliminaries.Categories.Shift.DetectingCommShift
public import Preliminaries.CohomologyOnSites.DerivedTensor.Assembly
public import Preliminaries.CohomologyOnSites.DerivedTensor.Exactness

/-!
# Exactness of the derived tensor product on K-flat models, at the canonical shift structure

For a K-flat complex `A`, the identification of `A ⊗^L_O -` with the descent of `Tot(A ⊗_O -)`
commutes with the shift carried by `DCAG.SheafOfModules.derivedTensorBifunctor_commShift₂Int`,
and likewise in the other variable; hence `A ⊗^L_O -` and `- ⊗^L_O B` are exact there
(Stacks 06YM, 05R7).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe c u d

namespace CategoryTheory.Localization

variable {C₁ C₂ D₁ D₂ E : Type*} [Category C₁] [Category C₂] [Category D₁] [Category D₂]
  [Category E] {M : Type*} [AddMonoid M] [HasShift C₂ M] [HasShift D₂ M] [HasShift E M]
  (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂) (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂)
  [L₁.IsLocalization W₁] [L₂.IsLocalization W₂]
  [W₁.ContainsIdentities] [W₂.ContainsIdentities] [L₂.CommShift M]
  (F : C₁ ⥤ C₂ ⥤ E) (F' : D₁ ⥤ D₂ ⥤ E) [Lifting₂ L₁ L₂ W₁ W₂ F F']
  [∀ X₁ : C₁, (F.obj X₁).CommShift M]
  [∀ (X₁ Y₁ : C₁) (f : X₁ ⟶ Y₁), NatTrans.CommShift (F.map f) M]

/-- The isomorphism `L₂ ⋙ F'.obj (L₁.obj X₁) ≅ F.obj X₁` of a lifting commutes with the shift,
for the commutation of `F'.obj (L₁.obj X₁)` with the shift of
`CategoryTheory.Localization.objCommShift`. -/
theorem objCommShift_fst_iso_hom (X₁ : C₁) :
    letI : (F'.obj (L₁.obj X₁)).CommShift M :=
      objCommShift L₁ L₂ W₁ W₂ F F' (L₁.obj X₁)
    letI := Lifting₂.fst L₁ L₂ W₁ W₂ F F' X₁
    NatTrans.CommShift
      (Lifting.iso L₂ W₂ (F.obj X₁) (F'.obj (L₁.obj X₁))).hom M := by
  let : (F'.obj (L₁.obj X₁)).CommShift M :=
    objCommShift L₁ L₂ W₁ W₂ F F' (L₁.obj X₁)
  let := Lifting₂.fst L₁ L₂ W₁ W₂ F F' X₁
  refine ⟨fun a ↦ ?_⟩
  ext X₂
  have e : ∀ Y₂, (Lifting.iso L₂ W₂ (F.obj X₁) (F'.obj (L₁.obj X₁))).hom.app Y₂ =
      ((Lifting₂.iso L₁ L₂ W₁ W₂ F F').hom.app X₁).app Y₂ := fun _ ↦ rfl
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.commShiftIso_comp_hom_app, objCommShift_commShiftIso_hom_app_app, e]
  simp [← Functor.map_comp_assoc, ← Functor.map_comp]

end CategoryTheory.Localization

end
