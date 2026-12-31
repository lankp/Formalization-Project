/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Monoidal/RigidJointlyFaithful.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Checking an exact pairing on a jointly faithful family of monoidal functors

Let `C` be a monoidal category, let `Fᵢ : C ⥤ Dᵢ` be a family of monoidal functors which is
jointly faithful (`CategoryTheory.JointlyFaithful`: a morphism of `C` is determined by its images
under the `Fᵢ`), and let `X, Y` be objects of `C` equipped with candidate data

`η : 𝟙 ⟶ X ⊗ Y`,  `ε : Y ⊗ X ⟶ 𝟙`

for an exact pairing. If each `Fᵢ` carries that data to the coevaluation and the evaluation of an
exact pairing of `Fᵢ X` and `Fᵢ Y`, then `(X, Y, η, ε)` is itself an exact pairing. This is the
formal content of "the two triangle identities are a local question": each identity is a single
equation between morphisms of `C`, so a family of functors which detects equality of morphisms
detects it.

Mathlib has the case of a single faithful functor, `CategoryTheory.ExactPairing.ofFaithful`, and
the direct image along a monoidal functor is
`CategoryTheory.ExactPairing.map` of `Preliminaries.Categories.Monoidal.Rigid`. The family
version below is what a proof that is local on a covering family needs, the family being the
restrictions to the members of the covering: those are monoidal by
`DCAG.SheafOfModules.SliceRestriction.overFunctorStrictMonoidal` and jointly faithful by
`DCAG.SheafOfModules.SliceRestriction.overFunctor_map_injective`, both of
`Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionMonoidal`, whose notes name this
lemma as what consumes them.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory

universe v₁ v₂ u₁ u₂ w

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {I : Type w} {D : I → Type u₂} [∀ i, Category.{v₂} (D i)] [∀ i, MonoidalCategory (D i)]

section OneTriangle

variable {X Y : C} (coev : 𝟙_ C ⟶ X ⊗ Y) (ev : Y ⊗ X ⟶ 𝟙_ C)
  (h : coev ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ev = (λ_ X).hom ≫ (ρ_ X).inv)

include h

/-- The triangle identity `(η ▷ X) ≫ α ≫ (X ◁ ε) = λ ≫ ρ⁻¹` in the `⊗≫` spelling of
`CategoryTheory.ExactPairing.evaluation_coevaluation''`, for candidate data rather than for the
coevaluation and the evaluation of a pairing. -/
private theorem evaluation_coevaluation_monoidalComp :
    coev ▷ X ⊗≫ X ◁ ev = ⊗𝟙.hom := by
  convert! h <;> simp [monoidalComp]

/-- Given `η : 𝟙 ⟶ X ⊗ Y` and `ε : Y ⊗ X ⟶ 𝟙` satisfying only the triangle
identity `(η ▷ X) ≫ α ≫ (X ◁ ε) = λ ≫ ρ⁻¹`, a morphism `f : W ⊗ X ⟶ T` is recovered from its
transpose `W ⟶ T ⊗ Y`. -/
theorem whiskerRight_transpose_comp_evaluation {W T : C} (f : W ⊗ X ⟶ T) :
    ((ρ_ W).inv ≫ W ◁ coev ≫ (α_ W X Y).inv ≫ f ▷ Y) ▷ X ≫
        (α_ T Y X).hom ≫ T ◁ ev ≫ (ρ_ T).hom = f := by
  calc
    _ = 𝟙 _ ⊗≫ W ◁ coev ▷ X ⊗≫ (f ▷ (Y ⊗ X) ≫ T ◁ ev) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ W ◁ (coev ▷ X ⊗≫ X ◁ ev) ⊗≫ f := by rw [← whisker_exchange]; monoidal
    _ = f := by rw [evaluation_coevaluation_monoidalComp coev ev h]; monoidal

/-- If the first triangle identity holds, then the composite `Y ⟶ Y` of the second one becomes the
identity after whiskering with `X` and evaluating. So the second identity follows from the first if
`c ▷ X ≫ ε = ε` implies `c = 𝟙 Y`. -/
theorem whiskerRight_snake_comp_evaluation :
    ((ρ_ Y).inv ≫ Y ◁ coev ≫ (α_ Y X Y).inv ≫ ev ▷ Y ≫ (λ_ Y).hom) ▷ X ≫ ev = ev := by
  calc
    _ = ((ρ_ Y).inv ≫ Y ◁ coev ≫ (α_ Y X Y).inv ≫ ev ▷ Y) ▷ X ≫
          ((λ_ Y).hom ▷ X ≫ ev) := by rw [comp_whiskerRight]; simp
    _ = ((ρ_ Y).inv ≫ Y ◁ coev ≫ (α_ Y X Y).inv ≫ ev ▷ Y) ▷ X ≫
          ((α_ (𝟙_ C) Y X).hom ≫ (𝟙_ C) ◁ ev ≫ (ρ_ (𝟙_ C)).hom) := by
      congr 1
      rw [← unitors_equal, leftUnitor_whiskerRight, Category.assoc,
        leftUnitor_naturality]
    _ = ev := whiskerRight_transpose_comp_evaluation coev ev h (W := Y) (T := 𝟙_ C) ev

/-- Let `η : 𝟙 ⟶ X ⊗ Y` and `ε : Y ⊗ X ⟶ 𝟙` satisfy the triangle identity for `X`, and suppose that
`c ▷ X ≫ ε = ε` implies `c = 𝟙 Y` for the endomorphisms `c` of `Y`. Then the triangle identity for
`Y` holds as well, so that `Y` is a left dual of `X`. -/
@[instance_reducible]
def ExactPairing.ofEvaluationCoevaluation
    (hdetect : ∀ c : Y ⟶ Y, c ▷ X ≫ ev = ev → c = 𝟙 Y) :
    ExactPairing X Y where
  coevaluation' := coev
  evaluation' := ev
  evaluation_coevaluation' := h
  coevaluation_evaluation' := by
    have hc := hdetect _ (whiskerRight_snake_comp_evaluation coev ev h)
    rw [Iso.eq_comp_inv _]
    simpa using (Iso.inv_comp_eq _).mp hc

end OneTriangle

end CategoryTheory

end
