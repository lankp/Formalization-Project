/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Shift/CommShiftAssocChain.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Composites of whiskerings and the shift

Composites of whiskerings and associators commute with the shifts if the given transformations do.
-/

@[expose] public section

namespace CategoryTheory.NatTrans

/-- The composite `q ⋙ (A ⋙ h) ⟶ (q ⋙ A) ⋙ h ⟶ (B ⋙ q') ⋙ h ⟶ B ⋙ (q' ⋙ h) ⟶ B ⋙ p` of
`θ : q ⋙ A ⟶ B ⋙ q'` and `leg : q' ⋙ h ⟶ p` commutes with the shifts if `θ` and `leg` do. -/
theorem commShift_assocChain {C D D' D'' E : Type*} [Category* C] [Category* D] [Category* D']
    [Category* D''] [Category* E] {M : Type*} [AddMonoid M] [HasShift C M] [HasShift D M]
    [HasShift D' M] [HasShift D'' M] [HasShift E M]
    (q : C ⥤ D) [q.CommShift M] (A : D ⥤ D') [A.CommShift M] (h : D' ⥤ E) [h.CommShift M]
    (B : C ⥤ D'') [B.CommShift M] (q' : D'' ⥤ D') [q'.CommShift M] (p : D'' ⥤ E) [p.CommShift M]
    (θ : q ⋙ A ⟶ B ⋙ q') (leg : q' ⋙ h ⟶ p)
    (hθ : NatTrans.CommShift θ M) (hleg : NatTrans.CommShift leg M) :
    NatTrans.CommShift ((Functor.associator q A h).inv ≫ Functor.whiskerRight θ h ≫
      (Functor.associator B q' h).hom ≫ Functor.whiskerLeft B leg) M := by
  have := hθ
  have := hleg
  infer_instance

/-- The composite `q ⋙ (A ⋙ h₁) ⟶ (q ⋙ A) ⋙ h₁ ⟶ (q ⋙ A) ⋙ h₂ ⟶ (B ⋙ q') ⋙ h₂ ⟶ B ⋙ (q' ⋙ h₂) ⟶ B ⋙
(u ⋙ q') ⟶ (B ⋙ u) ⋙ q' ⟶ (t ⋙ B) ⋙ q' ⟶ t ⋙ (B ⋙ q')` of `ν`, `θ`, `leg` and `rho` commutes with
the shifts if these do. The components of the second comparison of [Stacks, Tag 079U] have this
form. -/
theorem commShift_assocChain₄ {C₀ C₁ D₀ D₁ : Type*} [Category* C₀] [Category* C₁]
    [Category* D₀] [Category* D₁] {M : Type*} [AddMonoid M]
    [HasShift C₀ M] [HasShift C₁ M] [HasShift D₀ M] [HasShift D₁ M]
    (q : C₀ ⥤ D₀) [q.CommShift M] (A : D₀ ⥤ D₁) [A.CommShift M]
    (h₁ h₂ : D₁ ⥤ D₁) [h₁.CommShift M] [h₂.CommShift M]
    (B : C₀ ⥤ C₁) [B.CommShift M] (q' : C₁ ⥤ D₁) [q'.CommShift M]
    (u : C₁ ⥤ C₁) [u.CommShift M] (t : C₀ ⥤ C₀) [t.CommShift M]
    (ν : h₁ ⟶ h₂) (θ : q ⋙ A ⟶ B ⋙ q') (leg : q' ⋙ h₂ ⟶ u ⋙ q')
    (rho : B ⋙ u ⟶ t ⋙ B) (hν : NatTrans.CommShift ν M)
    (hθ : NatTrans.CommShift θ M) (hleg : NatTrans.CommShift leg M)
    (hrho : NatTrans.CommShift rho M) :
    NatTrans.CommShift ((Functor.associator q A h₁).inv ≫
      (Functor.whiskerLeft (q ⋙ A) ν ≫ Functor.whiskerRight θ h₂) ≫
      (Functor.associator B q' h₂).hom ≫ Functor.whiskerLeft B leg ≫
      (Functor.associator B u q').inv ≫ Functor.whiskerRight rho q' ≫
      (Functor.associator t B q').hom) M := by
  have := hν
  have := hθ
  have := hleg
  have := hrho
  infer_instance

/-- `commShift_assocChain₄` with the whiskerings of `ν` and `θ` in the other order. -/
theorem commShift_assocChain₄' {C₀ C₁ D₀ D₁ : Type*} [Category* C₀] [Category* C₁]
    [Category* D₀] [Category* D₁] {M : Type*} [AddMonoid M]
    [HasShift C₀ M] [HasShift C₁ M] [HasShift D₀ M] [HasShift D₁ M]
    (q : C₀ ⥤ D₀) [q.CommShift M] (A : D₀ ⥤ D₁) [A.CommShift M]
    (h₁ h₂ : D₁ ⥤ D₁) [h₁.CommShift M] [h₂.CommShift M]
    (B : C₀ ⥤ C₁) [B.CommShift M] (q' : C₁ ⥤ D₁) [q'.CommShift M]
    (u : C₁ ⥤ C₁) [u.CommShift M] (t : C₀ ⥤ C₀) [t.CommShift M]
    (ν : h₁ ⟶ h₂) (θ : q ⋙ A ⟶ B ⋙ q') (leg : q' ⋙ h₂ ⟶ u ⋙ q')
    (rho : B ⋙ u ⟶ t ⋙ B) (hν : NatTrans.CommShift ν M)
    (hθ : NatTrans.CommShift θ M) (hleg : NatTrans.CommShift leg M)
    (hrho : NatTrans.CommShift rho M) :
    NatTrans.CommShift ((Functor.associator q A h₁).inv ≫
      (Functor.whiskerRight θ h₁ ≫ Functor.whiskerLeft (B ⋙ q') ν) ≫
      (Functor.associator B q' h₂).hom ≫ Functor.whiskerLeft B leg ≫
      (Functor.associator B u q').inv ≫ Functor.whiskerRight rho q' ≫
      (Functor.associator t B q').hom) M := by
  have := hν
  have := hθ
  have := hleg
  have := hrho
  infer_instance

end CategoryTheory.NatTrans

end
