/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/Mates.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Changing the adjunction in a mate

Let `L₁ ⊣ R` and `L₂ ⊣ R` be two adjunctions with one right adjoint. The mates of a 2-cell between
right adjoints with respect to the two adjunctions differ by the canonical isomorphism of the left
adjoints. -/

@[expose] public section

open CategoryTheory TwoSquare

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace DCAG.CategoryTheory

variable {A : Type u₁} {B : Type u₂} {E : Type u₃} {F : Type u₄}
variable [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} E] [Category.{v₄} F]

/-- The conjugate, with respect to two adjunctions with the same right adjoint `R`, of the
canonical comparison of their left adjoints is the identity of `R`. -/
theorem conjugateEquiv_leftAdjointUniq_hom {L₁ L₂ : A ⥤ B} {R : B ⥤ A}
    (adj₁ : L₁ ⊣ R) (adj₂ : L₂ ⊣ R) :
    conjugateEquiv adj₂ adj₁ (Adjunction.leftAdjointUniq adj₁ adj₂).hom = 𝟙 R := by
  ext d
  simp only [conjugateEquiv_apply_app, NatTrans.id_app]
  rw [← Category.assoc, Adjunction.unit_leftAdjointUniq_hom_app,
    adj₂.right_triangle_components]

/-- Changing the right adjoint of an adjunction along an isomorphism `e : R ≅ R'` has `e.inv`
as the conjugate of the identity of the left adjoint. -/
theorem conjugateEquiv_ofNatIsoRight_id {L : A ⥤ B} {R R' : B ⥤ A} (adj : L ⊣ R) (e : R ≅ R') :
    conjugateEquiv (adj.ofNatIsoRight e) adj (𝟙 L) = e.inv := by
  ext d
  refine (adj.homEquiv (R'.obj d) d).symm.injective ?_
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, conjugateEquiv_counit]
  simp

/-- Let `adj : L ⊣ R` and `adj' : L' ⊣ R'` be adjunctions and `e : R ≅ R'`. The conjugate of the
comparison `CategoryTheory.Adjunction.leftAdjointUniq` of `L` and `L'`, as left adjoints of `R'`, is
`e.inv`. -/
theorem conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom
    {L L' : A ⥤ B} {R R' : B ⥤ A} (adj : L ⊣ R) (e : R ≅ R') (adj' : L' ⊣ R') :
    conjugateEquiv adj' adj
        (Adjunction.leftAdjointUniq (adj.ofNatIsoRight e) adj').hom = e.inv := by
  have h := conjugateEquiv_comp (adj₁ := adj') (adj₂ := adj.ofNatIsoRight e) (adj₃ := adj)
    (α := (Adjunction.leftAdjointUniq (adj.ofNatIsoRight e) adj').hom) (β := 𝟙 L)
  rw [conjugateEquiv_leftAdjointUniq_hom, conjugateEquiv_ofNatIsoRight_id] at h
  simp only [Category.id_comp] at h
  exact h.symm

variable {G : A ⥤ E} {H : B ⥤ F}

/-- Replacing the adjunction on the left-hand side of a mate by another adjunction with the
same right adjoint whiskers the mate by the canonical comparison of the two left adjoints. -/
theorem mateEquiv_symm_congr_left {L₁ L₂ : A ⥤ B} {R : B ⥤ A} {L₃ : E ⥤ F} {R₃ : F ⥤ E}
    (adj₁ : L₁ ⊣ R) (adj₂ : L₂ ⊣ R) (adj₃ : L₃ ⊣ R₃) (β : TwoSquare R H G R₃) :
    (mateEquiv adj₁ adj₃).symm β =
      ((mateEquiv adj₂ adj₃).symm β).whiskerLeft
        (Adjunction.leftAdjointUniq adj₂ adj₁).hom := by
  apply (mateEquiv adj₁ adj₃).injective
  rw [Equiv.apply_symm_apply, CategoryTheory.conjugateEquiv_mateEquiv_vcomp adj₁ adj₂ adj₃,
    Equiv.apply_symm_apply, conjugateEquiv_leftAdjointUniq_hom]
  ext d
  simp [TwoSquare.whiskerTop]

/-- Replacing the adjunction on the right-hand side of a mate by another adjunction with the
same right adjoint whiskers the mate by the canonical comparison of the two left adjoints. -/
theorem mateEquiv_symm_congr_right {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ L₃ : E ⥤ F} {R : F ⥤ E}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R) (adj₃ : L₃ ⊣ R) (β : TwoSquare R₁ H G R) :
    (mateEquiv adj₁ adj₃).symm β =
      ((mateEquiv adj₁ adj₂).symm β).whiskerRight
        (Adjunction.leftAdjointUniq adj₃ adj₂).hom := by
  apply (mateEquiv adj₁ adj₃).injective
  rw [Equiv.apply_symm_apply, CategoryTheory.mateEquiv_conjugateEquiv_vcomp adj₁ adj₂ adj₃,
    Equiv.apply_symm_apply, conjugateEquiv_leftAdjointUniq_hom]
  ext d
  simp [TwoSquare.whiskerBottom]

end DCAG.CategoryTheory

end
