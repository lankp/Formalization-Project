/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Monoidal/RigidAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Preliminaries.Tags.StacksAttribute

/-!
# Left duals as right adjoints compatible with tensor products

If `Y` is a left dual of `X`, then `- ⊗ Y` is right adjoint to `- ⊗ X`
(`CategoryTheory.tensorRightAdjunction`), and the adjunction is compatible with tensor products on
the left. Conversely, an adjunction `- ⊗ X ⊣ - ⊗ Y` compatible with tensor products on the left
makes `Y` a left dual of `X` ([Stacks, Tag 0FFR]). -/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section HomEquiv

variable (X Y A B : C) [ExactPairing X Y]

/-- The hom-set bijection underlying `tensorRightAdjunction X Y` is `tensorRightHomEquiv`. -/
theorem tensorRightAdjunction_homEquiv :
    (tensorRightAdjunction X Y).homEquiv A B = tensorRightHomEquiv A X Y B := by
  have h := Adjunction.mkOfHomEquiv_homEquiv
    (F := tensorRight X) (G := tensorRight Y)
    { homEquiv := fun A Z ↦ tensorRightHomEquiv A X Y Z
      homEquiv_naturality_left_symm := fun f g ↦ tensorRightHomEquiv_symm_naturality f g
      homEquiv_naturality_right := fun f g ↦ tensorRightHomEquiv_naturality f g }
  exact congrFun (congrFun h A) B

end HomEquiv

namespace Adjunction

variable {X Y : C}

/-- An adjunction between `- ⊗ X` and `- ⊗ Y` is compatible with the tensor structure if the
bijections `Hom(Z' ⊗ X, Z) ≃ Hom(Z', Z ⊗ Y)` commute with the tensor product with every object `W`
from the left. -/
@[stacks 0FFR]
def IsTensorCompatible (adj : tensorRight X ⊣ tensorRight Y) : Prop :=
  ∀ (W Z Z' : C) (f : Z' ⊗ X ⟶ Z),
    adj.homEquiv (W ⊗ Z') (W ⊗ Z) ((α_ W Z' X).hom ≫ W ◁ f)
      = W ◁ adj.homEquiv Z' Z f ≫ (α_ W Z Y).inv

variable (adj : tensorRight X ⊣ tensorRight Y)

/-- The candidate coevaluation `𝟙_ C ⟶ X ⊗ Y` of an adjunction `tensorRight X ⊣ tensorRight Y`: the
transpose of `(λ_ X).hom : 𝟙_ C ⊗ X ⟶ X`. -/
def tensorCoevaluation : 𝟙_ C ⟶ X ⊗ Y := adj.homEquiv (𝟙_ C) X (λ_ X).hom

/-- The candidate evaluation `Y ⊗ X ⟶ 𝟙_ C` of an adjunction `tensorRight X ⊣ tensorRight Y`: the
transpose of `(λ_ Y).inv : Y ⟶ 𝟙_ C ⊗ Y`. -/
def tensorEvaluation : Y ⊗ X ⟶ 𝟙_ C := (adj.homEquiv Y (𝟙_ C)).symm (λ_ Y).inv

/-- Unfolding lemma for `Adjunction.tensorCoevaluation`. -/
theorem tensorCoevaluation_def :
    adj.tensorCoevaluation = adj.homEquiv (𝟙_ C) X (λ_ X).hom := rfl

/-- Unfolding lemma for `Adjunction.tensorEvaluation`. -/
theorem tensorEvaluation_def :
    adj.tensorEvaluation = (adj.homEquiv Y (𝟙_ C)).symm (λ_ Y).inv := rfl

/-- The counit at `𝟙_ C` is the candidate evaluation, up to `Y ⊗ X ≅ (𝟙_ C ⊗ Y) ⊗ X`. -/
theorem counit_app_unit_eq :
    adj.counit.app (𝟙_ C) = (λ_ Y).hom ▷ X ≫ adj.tensorEvaluation := by
  rw [tensorEvaluation_def, adj.homEquiv_counit, Functor.flip_obj_map, curriedTensor_map_app,
    ← Category.assoc, ← comp_whiskerRight]
  simp

/-- If `tensorRight X` is an equivalence, the candidate evaluation of an adjunction
`tensorRight X ⊣ tensorRight Y` is an isomorphism. -/
theorem isIso_tensorEvaluation [(tensorRight X).IsEquivalence] :
    IsIso adj.tensorEvaluation := by
  have h : IsIso ((λ_ Y).hom ▷ X ≫ adj.tensorEvaluation) := by
    rw [← adj.counit_app_unit_eq]
    infer_instance
  exact IsIso.of_isIso_comp_left ((λ_ Y).hom ▷ X) adj.tensorEvaluation

end Adjunction

/-- The candidate evaluation of the adjunction attached to an exact pairing is the evaluation of
that pairing. -/
theorem tensorRightAdjunction_tensorEvaluation (X Y : C) [ExactPairing X Y] :
    (tensorRightAdjunction X Y).tensorEvaluation = ε_ X Y := by
  have hcoh : (λ_ Y).inv ▷ X ≫ (α_ (𝟙_ C) Y X).hom ≫ (λ_ (Y ⊗ X)).hom = 𝟙 (Y ⊗ X) := by
    monoidal
  rw [Adjunction.tensorEvaluation_def, tensorRightAdjunction_homEquiv]
  change (λ_ Y).inv ▷ X ≫ (α_ _ _ _).hom ≫ _ ◁ ε_ X Y ≫ (ρ_ (𝟙_ C)).hom = ε_ X Y
  rw [← unitors_equal, leftUnitor_naturality, reassoc_of% hcoh]

/-- The evaluation of an exact pairing of `X` and `Y` is an isomorphism if `tensorRight X` is an
equivalence. -/
theorem ExactPairing.isIso_evaluation (X Y : C) [ExactPairing X Y]
    [(tensorRight X).IsEquivalence] : IsIso (ε_ X Y) := by
  rw [← tensorRightAdjunction_tensorEvaluation X Y]
  exact (tensorRightAdjunction X Y).isIso_tensorEvaluation

namespace Adjunction.IsTensorCompatible

variable {X Y : C} {adj : tensorRight X ⊣ tensorRight Y}

/-- The inverse form of tensor compatibility: tensoring on the left by `W` also commutes with the
inverse of the adjunction bijection. -/
theorem homEquiv_symm (h : adj.IsTensorCompatible) (W Z Z' : C) (g : Z' ⟶ Z ⊗ Y) :
    (adj.homEquiv (W ⊗ Z') (W ⊗ Z)).symm (W ◁ g ≫ (α_ W Z Y).inv)
      = (α_ W Z' X).hom ≫ W ◁ (adj.homEquiv Z' Z).symm g := by
  have key := h W Z Z' ((adj.homEquiv Z' Z).symm g)
  rw [Equiv.apply_symm_apply] at key
  rw [← key, Equiv.symm_apply_apply]

/-- For a tensor-compatible adjunction, every component of the unit is determined by the
candidate coevaluation. -/
theorem unit_app (h : adj.IsTensorCompatible) (W : C) :
    adj.unit.app W = (ρ_ W).inv ≫ W ◁ adj.tensorCoevaluation ≫ (α_ W X Y).inv := by
  have key := h W X (𝟙_ C) (λ_ X).hom
  rw [adj.homEquiv_unit, Functor.flip_obj_map, curriedTensor_map_app,
    MonoidalCategory.triangle] at key
  have hnat : adj.unit.app (W ⊗ 𝟙_ C) ≫ ((ρ_ W).hom ▷ X) ▷ Y = (ρ_ W).hom ≫ adj.unit.app W :=
    (adj.unit.naturality (ρ_ W).hom).symm
  rw [hnat] at key
  rw [adj.tensorCoevaluation_def, ← key]
  simp

/-- For a tensor-compatible adjunction, every component of the counit is determined by the
candidate evaluation. -/
theorem counit_app (h : adj.IsTensorCompatible) (W : C) :
    adj.counit.app W = (α_ W Y X).hom ≫ W ◁ adj.tensorEvaluation ≫ (ρ_ W).hom := by
  have key := h.homEquiv_symm W (𝟙_ C) Y (λ_ Y).inv
  rw [adj.homEquiv_counit, Functor.flip_obj_map, curriedTensor_map_app] at key
  have hcoh : W ◁ (λ_ Y).inv ≫ (α_ W (𝟙_ C) Y).inv = (ρ_ W).inv ▷ Y := by monoidal
  rw [hcoh] at key
  have hnat : ((ρ_ W).inv ▷ Y) ▷ X ≫ adj.counit.app (W ⊗ 𝟙_ C)
      = adj.counit.app W ≫ (ρ_ W).inv := adj.counit.naturality (ρ_ W).inv
  rw [hnat] at key
  rw [adj.tensorEvaluation_def, ← Category.assoc, ← key]
  simp

/-- The `evaluation_coevaluation` triangle identity for the candidate coevaluation and evaluation
of a tensor-compatible adjunction. -/
theorem evaluation_coevaluation (h : adj.IsTensorCompatible) :
    adj.tensorCoevaluation ▷ X ≫ (α_ X Y X).hom ≫ X ◁ adj.tensorEvaluation
      = (λ_ X).hom ≫ (ρ_ X).inv := by
  have key : adj.unit.app (𝟙_ C) ▷ X ≫ adj.counit.app (𝟙_ C ⊗ X) = 𝟙 (𝟙_ C ⊗ X) :=
    adj.left_triangle_components (𝟙_ C)
  rw [h.unit_app, h.counit_app] at key
  rw [← Category.id_comp ((λ_ X).hom ≫ (ρ_ X).inv), ← key]
  monoidal

/-- The `coevaluation_evaluation` triangle identity for the candidate coevaluation and evaluation
of a tensor-compatible adjunction. -/
theorem coevaluation_evaluation (h : adj.IsTensorCompatible) :
    Y ◁ adj.tensorCoevaluation ≫ (α_ Y X Y).inv ≫ adj.tensorEvaluation ▷ Y
      = (ρ_ Y).hom ≫ (λ_ Y).inv := by
  have key : adj.unit.app (𝟙_ C ⊗ Y) ≫ adj.counit.app (𝟙_ C) ▷ Y = 𝟙 (𝟙_ C ⊗ Y) :=
    adj.right_triangle_components (𝟙_ C)
  rw [h.unit_app, h.counit_app] at key
  rw [← Category.comp_id ((ρ_ Y).hom ≫ (λ_ Y).inv), ← key]
  monoidal

/-- An adjunction `tensorRight X ⊣ tensorRight Y` compatible with tensor products makes `Y` a left
dual of `X`. -/
@[instance_reducible, stacks 0FFR]
def exactPairing (h : adj.IsTensorCompatible) : ExactPairing X Y where
  coevaluation' := adj.tensorCoevaluation
  evaluation' := adj.tensorEvaluation
  coevaluation_evaluation' := h.coevaluation_evaluation
  evaluation_coevaluation' := h.evaluation_coevaluation

end Adjunction.IsTensorCompatible

end CategoryTheory

/- Stacks 0FFR, first assertion: since `Z ↦ Z ⊗ Y` is a right adjoint of `Z' ↦ Z' ⊗ X` when `Y`
is a left dual of `X`, uniqueness of adjoints makes a left dual unique up to unique isomorphism.
Stacks' "`Y` is a left dual of `X`" is Mathlib's `ExactPairing X Y`, so two left duals `Y₁`, `Y₂`
of `X` are compared by `rightDualIso : ExactPairing X Y₁ → ExactPairing X Y₂ → (Y₁ ≅ Y₂)`
(Mathlib's `leftDualIso` is the mirror statement, for `ExactPairing Y₁ X` and `ExactPairing Y₂ X`).
The uniqueness of that isomorphism is `CategoryTheory.ExactPairing.existsUnique_iso`. -/
add_to_stacks 0FFR CategoryTheory.rightDualIso
