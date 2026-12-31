/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Localization/ExactDerivedComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Preliminaries.Categories.Localization.LeftDerivedByResolutions

/-!
# Left derived functors intertwined by exact functors

Let `L₁`, `L₁'`, `L₂`, `L₂'` be localizations, for instance from homotopy categories to derived
categories, `Lg` and `Mg` left derived functors of `gK ⋙ L₁'` and `hK ⋙ L₂'`, and `ε` functors
compatible with the localizations. An isomorphism `u : εK ⋙ hK ≅ gK ⋙ εK'` induces a comparison
`εD ⋙ Mg ⟶ Lg ⋙ εD'`, which is invertible if `Lg` is computed by a resolving class that `εK` carries
into objects at which the comparison of `Mg` is invertible. -/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

section Comparison

variable {C₁ D₁ C₁' D₁' C₂ D₂ C₂' D₂' : Type*} [Category* C₁] [Category* D₁] [Category* C₁']
  [Category* D₁'] [Category* C₂] [Category* D₂] [Category* C₂'] [Category* D₂']
  {L₁ : C₁ ⥤ D₁} {L₁' : C₁' ⥤ D₁'} {L₂ : C₂ ⥤ D₂} {L₂' : C₂' ⥤ D₂'}
  {εK : C₁ ⥤ C₂} {εK' : C₁' ⥤ C₂'} {εD : D₁ ⥤ D₂} {εD' : D₁' ⥤ D₂'}
  (e : L₁ ⋙ εD ≅ εK ⋙ L₂) (e' : L₁' ⋙ εD' ≅ εK' ⋙ L₂')
  {gK : C₁ ⥤ C₁'} {Lg : D₁ ⥤ D₁'} (αg : L₁ ⋙ Lg ⟶ gK ⋙ L₁')
  {hK : C₂ ⥤ C₂'} {Mg : D₂ ⥤ D₂'} (βg : L₂ ⋙ Mg ⟶ hK ⋙ L₂')
  (u : εK ⋙ hK ≅ gK ⋙ εK')

/-- The transformation `L₁ ⋙ εD ⋙ Mg ⟶ gK ⋙ L₁' ⋙ εD'` composed of `e`, the comparison `βg` of `Mg`,
`u` and `e'`. -/
def exactDerivedCompCounit : L₁ ⋙ εD ⋙ Mg ⟶ (gK ⋙ L₁') ⋙ εD' where
  app X := Mg.map (e.hom.app X) ≫ βg.app (εK.obj X) ≫ L₂'.map (u.hom.app X) ≫
    e'.inv.app (gK.obj X)
  naturality X Y φ := by
    have h₁ := e.hom.naturality φ
    have h₂ := βg.naturality (εK.map φ)
    have h₃ := u.hom.naturality φ
    have h₄ := e'.inv.naturality (gK.map φ)
    simp only [Functor.comp_obj, Functor.comp_map] at h₁ h₂ h₃ h₄ ⊢
    rw [← Mg.map_comp_assoc, h₁, Mg.map_comp_assoc, reassoc_of% h₂, ← L₂'.map_comp_assoc, h₃,
      L₂'.map_comp_assoc, h₄]
    simp only [Category.assoc]

/-- The component of `exactDerivedCompCounit` at an object. -/
theorem exactDerivedCompCounit_app (X : C₁) :
    (exactDerivedCompCounit e e' βg u).app X =
      Mg.map (e.hom.app X) ≫ βg.app (εK.obj X) ≫ L₂'.map (u.hom.app X) ≫
        e'.inv.app (gK.obj X) :=
  rfl

/-- If `Lg` is a left derived functor of `gK ⋙ L₁'` and `gK ⋙ L₁'` inverts the morphisms of `W₁`
between objects of a resolving class `P`, then `Lg ⋙ εD'` is a left derived functor of
`gK ⋙ L₁' ⋙ εD'`. -/
theorem isLeftDerivedFunctor_comp_of_inverts_on_resolutions (W₁ : MorphismProperty C₁)
    [L₁.IsLocalization W₁] [W₁.HasRightCalculusOfFractions] [Lg.IsLeftDerivedFunctor αg W₁]
    (P : ObjectProperty C₁)
    (hP : ∀ X : C₁, ∃ (Y : C₁) (_ : P Y) (s : Y ⟶ X), W₁ s)
    (hF : ∀ {X Y : C₁} (s : X ⟶ Y), W₁ s → P X → P Y → IsIso ((gK ⋙ L₁').map s)) :
    (Lg ⋙ εD').IsLeftDerivedFunctor
      ((Functor.associator L₁ Lg εD').inv ≫ Functor.whiskerRight αg εD') W₁ :=
  LeftDerivedByResolutions.isLeftDerivedFunctor_postcomp_of_resolutions W₁ P hP (gK ⋙ L₁') hF L₁
    Lg αg εD'

variable (W₁ : MorphismProperty C₁) [L₁.IsLocalization W₁]
  [(Lg ⋙ εD').IsLeftDerivedFunctor
    ((Functor.associator L₁ Lg εD').inv ≫ Functor.whiskerRight αg εD') W₁]

/-- The comparison `εD ⋙ Mg ⟶ Lg ⋙ εD'` induced by `u : εK ⋙ hK ≅ gK ⋙ εK'`. -/
def exactDerivedComparison : εD ⋙ Mg ⟶ Lg ⋙ εD' :=
  (Lg ⋙ εD').leftDerivedLift ((Functor.associator L₁ Lg εD').inv ≫ Functor.whiskerRight αg εD')
    W₁ (εD ⋙ Mg) (exactDerivedCompCounit e e' βg u)

/-- `exactDerivedComparison` is invertible if `Lg` is computed on a resolving class `P` that `εK`
carries into objects at which `βg` is invertible. -/
theorem isIso_exactDerivedComparison [W₁.HasRightCalculusOfFractions] (P : ObjectProperty C₁)
    (hP : ∀ X : C₁, ∃ (Y : C₁) (_ : P Y) (s : Y ⟶ X), W₁ s)
    (hF : ∀ {X Y : C₁} (s : X ⟶ Y), W₁ s → P X → P Y → IsIso ((gK ⋙ L₁').map s))
    (hβ : ∀ X : C₁, P X → IsIso (βg.app (εK.obj X))) :
    IsIso (exactDerivedComparison e e' αg βg u W₁) := by
  have hFG : ∀ {X Y : C₁} (s : X ⟶ Y), W₁ s → P X → P Y →
      IsIso (((gK ⋙ L₁') ⋙ εD').map s) := fun s hs hX hY ↦ by
    have := hF s hs hX hY
    exact Functor.map_isIso εD' ((gK ⋙ L₁').map s)
  have hτ : ∀ X : C₁, P X → IsIso ((exactDerivedCompCounit e e' βg u).app X) := fun X hX ↦ by
    have := hβ X hX
    rw [exactDerivedCompCounit_app]
    infer_instance
  have := LeftDerivedByResolutions.isLeftDerivedFunctor_of_isIso_on_resolutions W₁ P hP
    ((gK ⋙ L₁') ⋙ εD') hFG L₁ (εD ⋙ Mg) (exactDerivedCompCounit e e' βg u) hτ
  exact ((Lg ⋙ εD').isLeftDerivedFunctor_iff_isIso_leftDerivedLift
    ((Functor.associator L₁ Lg εD').inv ≫ Functor.whiskerRight αg εD') W₁ (εD ⋙ Mg)
    (exactDerivedCompCounit e e' βg u)).1 this

end Comparison

end CategoryTheory.Functor

end
