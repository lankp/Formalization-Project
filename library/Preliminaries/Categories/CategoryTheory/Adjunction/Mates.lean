/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/Mates.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Changing the adjunction in a mate, and mates under the hom-set bijection

Let `L₁ ⊣ R` and `L₂ ⊣ R` be two adjunctions with the same right adjoint.  The two left
adjoints are canonically isomorphic, by `CategoryTheory.Adjunction.leftAdjointUniq`, and this
file records what that does to the mates correspondence: a 2-cell between right adjoints has
mates with respect to either adjunction, and the two mates differ by whiskering with the
canonical isomorphism.

The file also records how conjugates and mates act on individual morphisms through the
hom-set bijections of the adjunctions involved.  For a square of adjunctions, transposing a
morphism `L_a X ⟶ Y` along the bottom-right route and transposing it along the top-left route
differ exactly by the mate of the given 2-cell; this is the element-level form of the mates
correspondence, and it is what identifies a base-change comparison map on a square with the
transpose of a morphism.

## Main results

* `DCAG.CategoryTheory.conjugateEquiv_leftAdjointUniq_hom`: the conjugate of the canonical
  comparison of two left adjoints of the same functor is the identity.
* `DCAG.CategoryTheory.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom`: for two adjunctions
  whose right adjoints are merely isomorphic, the conjugate of the canonical comparison of the
  left adjoints is the inverse of the given isomorphism of the right adjoints.
* `DCAG.CategoryTheory.mateEquiv_symm_congr_left` and
  `DCAG.CategoryTheory.mateEquiv_symm_congr_right`: replacing the left-hand (respectively
  right-hand) adjunction of a mate by another adjunction with the same right adjoint whiskers
  the mate by the canonical comparison of the two left adjoints.

## Implementation notes

The first two statements are immediate from Mathlib's
`CategoryTheory.conjugateEquiv_mateEquiv_vcomp` and
`CategoryTheory.mateEquiv_conjugateEquiv_vcomp`, which compute the mate of a 2-cell
whiskered by a natural transformation on one side in terms of the conjugate of that
transformation.  The content is therefore entirely in
`conjugateEquiv_leftAdjointUniq_hom`, which says that the relevant conjugate is the identity;
that in turn is the triangle identity, via
`CategoryTheory.Adjunction.unit_leftAdjointUniq_hom_app`.

`homEquiv_mate` is deduced from `homEquiv_conjugate` applied to the composite adjunctions
`a.comp b` and `c.comp d`, after which `CategoryTheory.Adjunction.comp_homEquiv` splits both
sides into the two one-step transposes and `CategoryTheory.unit_mateEquiv_symm` identifies the
remaining comparison.
-/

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

/-- Let `adj : L ⊣ R` and `adj' : L' ⊣ R'` be adjunctions and `e : R ≅ R'` an isomorphism of
their right adjoints. Then `L` and `L'` are two left adjoints of `R'`, hence compared by
`CategoryTheory.Adjunction.leftAdjointUniq`, and the conjugate of that comparison is `e.inv`.

This is what fixes the normalization of the comparison of left adjoints induced by a comparison
of right adjoints: the comparison is the one whose mate is the given one. -/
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
