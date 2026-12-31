/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Monoidal/ExactPairingOfTensorHomDiagonal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import Preliminaries.Categories.Adjunction.PullbackInternalHomPushforward
public import Preliminaries.Categories.Monoidal.Rigid

/-!
# A left dual from an invertible tensor–Hom diagonal

Let `C` be a monoidal category in which `- ⊗ E` has a right adjoint `H(E, -)` for each object
`E`, with counit `ε_K : H(E, K) ⊗ E ⟶ K`. Write `E^∨ = H(E, 𝟙)`. If the tensor–Hom diagonal
`t : E ⊗ E^∨ ⟶ H(E, E ⊗ 𝟙) ≅ H(E, E)` is invertible, then `E^∨` is a left dual of `E`: the
evaluation is `ε_𝟙 : E^∨ ⊗ E ⟶ 𝟙` and the coevaluation is `t⁻¹` applied to the section
`𝟙 ⟶ H(E, E)` adjoint to the left unitor of `E`.

## Main definitions

* `CategoryTheory.PullbackInternalHom.exactPairingOfIsIsoLeftTensorHomDiagonal`: the exact
  pairing of `E` with `H(E, 𝟙)` when the tensor–Hom diagonal is invertible.

## Main results

* `CategoryTheory.PullbackInternalHom.whiskerRight_unitTensorHomDiagonal_comp_counit`: the
  diagonal followed by the counit is the evaluation of the second factor.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Opposite

namespace CategoryTheory.PullbackInternalHom

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (H : Cᵒᵖ ⥤ C ⥤ C)
  (adj : ∀ P : C, (curriedTensor C).flip.obj P ⊣ H.obj (op P))

/-- The tensor–Hom diagonal `E ⊗ H(E, 𝟙) ⟶ H(E, E)` at the unit, followed by `H(E, ρ_E)`. -/
def unitTensorHomDiagonal (E : C) :
    E ⊗ (H.obj (op E)).obj (𝟙_ C) ⟶ (H.obj (op E)).obj E :=
  leftTensorHomDiagonal (curriedTensor C) H adj (fun A B D ↦ α_ A B D) E E (𝟙_ C) ≫
    (H.obj (op E)).map (ρ_ E).hom

/-- The adjoint of `f : A ⊗ X ⟶ K`, whiskered by `X` and followed by the counit, is `f`. -/
private theorem whiskerRight_homEquiv_comp_counit {X K A : C} (f : A ⊗ X ⟶ K) :
    (adj X).homEquiv A K f ▷ X ≫ (adj X).counit.app K = f :=
  ((adj X).homEquiv_counit (g := (adj X).homEquiv A K f)).symm.trans (Equiv.symm_apply_apply _ _)

/-- The map `t : E ⊗ H(E, 𝟙) ⟶ H(E, E)` followed by the counit is the evaluation of the second
factor: `(t ▷ E) ≫ ε_E = α ≫ (E ◁ ε_𝟙) ≫ ρ_E`. -/
theorem whiskerRight_unitTensorHomDiagonal_comp_counit (E : C) :
    unitTensorHomDiagonal H adj E ▷ E ≫ (adj E).counit.app E =
      (α_ E ((H.obj (op E)).obj (𝟙_ C)) E).hom ≫ E ◁ (adj E).counit.app (𝟙_ C) ≫
        (ρ_ E).hom := by
  have h1 : leftTensorHomDiagonal (curriedTensor C) H adj (fun A B D ↦ α_ A B D) E E (𝟙_ C) ▷ E ≫
      (adj E).counit.app (E ⊗ 𝟙_ C) = (α_ E ((H.obj (op E)).obj (𝟙_ C)) E).hom ≫
        E ◁ (adj E).counit.app (𝟙_ C) :=
    whiskerRight_homEquiv_comp_counit H adj _
  have h2 := (adj E).counit.naturality (ρ_ E).hom
  simp only [Functor.comp_map, Functor.id_map] at h2
  simp only [unitTensorHomDiagonal, MonoidalCategory.comp_whiskerRight, Category.assoc]
  change _ ≫ ((curriedTensor C).flip.obj E).map _ ≫ _ = _
  rw [h2]
  rw [← Category.assoc, h1, Category.assoc]

variable (E : C) [IsIso (leftTensorHomDiagonal (curriedTensor C) H adj (fun A B D ↦ α_ A B D) E E
  (𝟙_ C))]

/-- The diagonal `E ⊗ H(E, 𝟙) ⟶ H(E, E)` is invertible. -/
instance : IsIso (unitTensorHomDiagonal H adj E) := by
  unfold unitTensorHomDiagonal; infer_instance

/-- The coevaluation `𝟙 ⟶ E ⊗ H(E, 𝟙)`: the section of `H(E, E)` adjoint to `λ_E`, followed by
the inverse of the diagonal. -/
def tensorHomDiagonalCoevaluation : 𝟙_ C ⟶ E ⊗ (H.obj (op E)).obj (𝟙_ C) :=
  (adj E).homEquiv _ _ (λ_ E).hom ≫ inv (unitTensorHomDiagonal H adj E)

/-- The first zigzag identity: `(η ▷ E) ≫ α ≫ (E ◁ ε_𝟙) = λ_E ≫ ρ_E⁻¹`, where `η` is
`tensorHomDiagonalCoevaluation`. -/
theorem tensorHomDiagonalCoevaluation_evaluation :
    tensorHomDiagonalCoevaluation H adj E ▷ E ≫ (α_ _ _ _).hom ≫
        E ◁ (adj E).counit.app (𝟙_ C) = (λ_ E).hom ≫ (ρ_ E).inv := by
  rw [← cancel_mono (ρ_ E).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← whiskerRight_unitTensorHomDiagonal_comp_counit,
    ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, tensorHomDiagonalCoevaluation,
    Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact whiskerRight_homEquiv_comp_counit H adj _

/-- The interchange step: evaluating the outer pair first. -/
private theorem evaluation_interchange {D E' : C} (e : D ⊗ E' ⟶ 𝟙_ C) :
    (e ▷ D) ▷ E' ≫ (λ_ D).hom ▷ E' ≫ e =
      (α_ (D ⊗ E') D E').hom ≫ (D ⊗ E') ◁ e ≫ (ρ_ (D ⊗ E')).hom ≫ e := by
  rw [leftUnitor_whiskerRight]
  simp only [Category.assoc]
  rw [associator_naturality_left_assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc,
    unitors_equal, rightUnitor_naturality]

/-- The structural part of the second zigzag identity. -/
private theorem zigzag_structural {D E' : C} (c : 𝟙_ C ⟶ E' ⊗ D) (e : D ⊗ E' ⟶ 𝟙_ C) :
    (D ◁ c) ▷ E' ≫ (α_ D E' D).inv ▷ E' ≫ (α_ (D ⊗ E') D E').hom ≫ (D ⊗ E') ◁ e =
      (α_ D (𝟙_ C) E').hom ≫ D ◁ (c ▷ E' ≫ (α_ E' D E').hom ≫ E' ◁ e) ≫
        (α_ D E' (𝟙_ C)).inv := by
  monoidal

private theorem unitors_structural (D E' : C) :
    (α_ D (𝟙_ C) E').hom ≫ D ◁ ((λ_ E').hom ≫ (ρ_ E').inv) ≫ (α_ D E' (𝟙_ C)).inv ≫
        (ρ_ (D ⊗ E')).hom = (ρ_ D).hom ▷ E' := by
  monoidal

/-- The second zigzag identity: `(E^∨ ◁ η) ≫ α⁻¹ ≫ (ε_𝟙 ▷ E^∨) = ρ_{E^∨} ≫ λ_{E^∨}⁻¹`, where
`E^∨ = H(E, 𝟙)` and `η` is `tensorHomDiagonalCoevaluation`. -/
theorem tensorHomDiagonalEvaluation_coevaluation :
    (H.obj (op E)).obj (𝟙_ C) ◁ tensorHomDiagonalCoevaluation H adj E ≫ (α_ _ _ _).inv ≫
        (adj E).counit.app (𝟙_ C) ▷ (H.obj (op E)).obj (𝟙_ C) =
      (ρ_ ((H.obj (op E)).obj (𝟙_ C))).hom ≫ (λ_ ((H.obj (op E)).obj (𝟙_ C))).inv := by
  rw [← cancel_mono (λ_ ((H.obj (op E)).obj (𝟙_ C))).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply ((adj E).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  change (_ ▷ E) ≫ _ = (_ ▷ E) ≫ _
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [evaluation_interchange, reassoc_of% zigzag_structural,
    tensorHomDiagonalCoevaluation_evaluation]
  exact (reassoc_of% (unitors_structural ((H.obj (op E)).obj (𝟙_ C)) E)) _

/-- If `E ⊗ H(E, 𝟙) ⟶ H(E, E ⊗ 𝟙)` is an isomorphism, then `H(E, 𝟙)` is a left dual of `E`, with the
counit `H(E, 𝟙) ⊗ E ⟶ 𝟙` as evaluation. -/
@[instance_reducible]
def exactPairingOfIsIsoLeftTensorHomDiagonal : ExactPairing E ((H.obj (op E)).obj (𝟙_ C)) where
  coevaluation' := tensorHomDiagonalCoevaluation H adj E
  evaluation' := (adj E).counit.app (𝟙_ C)
  coevaluation_evaluation' := tensorHomDiagonalEvaluation_coevaluation H adj E
  evaluation_coevaluation' := tensorHomDiagonalCoevaluation_evaluation H adj E

/-- The evaluation of `exactPairingOfIsIsoLeftTensorHomDiagonal` is the counit at `𝟙`. -/
theorem exactPairingOfIsIsoLeftTensorHomDiagonal_evaluation :
    @ExactPairing.evaluation _ _ _ E _ (exactPairingOfIsIsoLeftTensorHomDiagonal H adj E) =
      (adj E).counit.app (𝟙_ C) :=
  rfl

end CategoryTheory.PullbackInternalHom
