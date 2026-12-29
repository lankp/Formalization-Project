/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Localization/ExactDerivedComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Preliminaries.Categories.Localization.LeftDerivedByResolutions

/-!
# Left derived functors intertwined by exact functors

Let `L₁ : C₁ ⥤ D₁`, `L₁' : C₁' ⥤ D₁'`, `L₂ : C₂ ⥤ D₂` and `L₂' : C₂' ⥤ D₂'` be localizations
(in the application: homotopy categories and derived categories of two pairs of abelian
categories), let `Lg : D₁ ⥤ D₁'` and `Mg : D₂ ⥤ D₂'` be left derived functors of `gK ⋙ L₁'` and
`hK ⋙ L₂'` with comparisons `αg` and `βg`, and let `ε` be functors `C₁ ⥤ C₂`, `C₁' ⥤ C₂'` and
`D₁ ⥤ D₂`, `D₁' ⥤ D₂'` compatible with the localizations (`e`, `e'`; for an exact functor of
abelian categories these are `CategoryTheory.Functor.mapDerivedCategoryFactorsh`).  An
identification `u : εK ⋙ hK ≅ gK ⋙ εK'` of the underived functors then induces, by the universal
property of the left derived functor `Lg ⋙ εD'`, a comparison `εD ⋙ Mg ⟶ Lg ⋙ εD'`
(`CategoryTheory.Functor.exactDerivedComparison`).  It is invertible when `Lg` is computed by a
resolving class that `εK` carries into objects at which `βg` is invertible.

These comparisons are compatible with composition
(`CategoryTheory.Functor.exactDerivedComparison_comp`): given composition isomorphisms of the
derived functors on both sides that are characterized by their comparisons in the usual way, the
compatibility of the derived comparisons with them reduces to the compatibility of the underived
identifications `u` with the underived compositors.

## Main definitions

* `CategoryTheory.Functor.exactDerivedCompCounit`: `εD ⋙ Mg`, read on `C₁`, compared with
  `gK ⋙ L₁' ⋙ εD'`.
* `CategoryTheory.Functor.exactDerivedComparison`: the induced comparison `εD ⋙ Mg ⟶ Lg ⋙ εD'`.

## Main results

* `CategoryTheory.Functor.isIso_exactDerivedComparison`: it is invertible, given a resolving
  class.
-/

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

/-- The functor `εD ⋙ Mg` read on `C₁`, compared with `gK ⋙ L₁' ⋙ εD'`: the identification `e`,
then the comparison `βg` of `Mg`, then the underived identification `u`, then `e'`. -/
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

/-- The component of `CategoryTheory.Functor.exactDerivedCompCounit` at `X : C₁` is the composite
of `Mg.map (e.hom.app X)`, `βg.app (εK.obj X)`, `L₂'.map (u.hom.app X)` and
`e'.inv.app (gK.obj X)`. -/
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

/-- **The comparison `εD ⋙ Mg ⟶ Lg ⋙ εD'` induced by an underived identification**
`u : εK ⋙ hK ≅ gK ⋙ εK'`, through the universal property of the left derived functor
`Lg ⋙ εD'` of `gK ⋙ L₁' ⋙ εD'`. -/
def exactDerivedComparison : εD ⋙ Mg ⟶ Lg ⋙ εD' :=
  (Lg ⋙ εD').leftDerivedLift ((Functor.associator L₁ Lg εD').inv ≫ Functor.whiskerRight αg εD')
    W₁ (εD ⋙ Mg) (exactDerivedCompCounit e e' βg u)

/-- **`CategoryTheory.Functor.exactDerivedComparison` is invertible** when `Lg` is computed on a
resolving class `P` which `εK` carries into objects at which `βg` is invertible. -/
theorem isIso_exactDerivedComparison [W₁.HasRightCalculusOfFractions] (P : ObjectProperty C₁)
    (hP : ∀ X : C₁, ∃ (Y : C₁) (_ : P Y) (s : Y ⟶ X), W₁ s)
    (hF : ∀ {X Y : C₁} (s : X ⟶ Y), W₁ s → P X → P Y → IsIso ((gK ⋙ L₁').map s))
    (hβ : ∀ X : C₁, P X → IsIso (βg.app (εK.obj X))) :
    IsIso (exactDerivedComparison e e' αg βg u W₁) := by
  have hFG : ∀ {X Y : C₁} (s : X ⟶ Y), W₁ s → P X → P Y →
      IsIso (((gK ⋙ L₁') ⋙ εD').map s) := fun s hs hX hY => by
    have := hF s hs hX hY
    exact Functor.map_isIso εD' ((gK ⋙ L₁').map s)
  have hτ : ∀ X : C₁, P X → IsIso ((exactDerivedCompCounit e e' βg u).app X) := fun X hX => by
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
