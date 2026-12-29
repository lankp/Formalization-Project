/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Monoidal/Rigid.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Retract
import Preliminaries.Tags.StacksAttribute

/-!
# Duals in a monoidal category

Mathlib coverage for Stacks chapter 4 (Categories) section 43.

## Main definitions

* `CategoryTheory.ExactPairing.map`: a monoidal functor carries a left dual to a left dual.
  Mathlib has only the reflection `CategoryTheory.ExactPairing.ofFaithful` along a faithful
  monoidal functor, not this direct image.
* `CategoryTheory.ExactPairing.retractOfCoevaluationFactors`: if the coevaluation of an exact
  pairing factors through `K ⊗ Y` along a morphism `K ⟶ X`, then `X` is a retract of `K`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalCategory C] [MonoidalCategory D]

/-- **A monoidal functor carries a left dual to a left dual.** If `Y` is a left dual of `X`,
then `F.obj Y` is a left dual of `F.obj X`: the coevaluation and the evaluation are the images
of those of `X, Y` conjugated by the unit and tensor structure maps of `F`. -/
@[instance_reducible]
def ExactPairing.map (F : C ⥤ D) [F.Monoidal] (X Y : C) [ExactPairing X Y] :
    ExactPairing (F.obj X) (F.obj Y) where
  coevaluation' := ε F ≫ F.map (η_ X Y) ≫ δ F X Y
  evaluation' := μ F Y X ≫ F.map (ε_ X Y) ≫ η F
  evaluation_coevaluation' := by
    have key : ∀ {Z : D} (h : F.obj (X ⊗ 𝟙_ C) ⟶ Z),
        F.map (η_ X Y ▷ X) ≫ F.map (α_ X Y X).hom ≫ F.map (X ◁ ε_ X Y) ≫ h =
          F.map (λ_ X).hom ≫ F.map (ρ_ X).inv ≫ h := fun h => by
      simp only [← Functor.map_comp_assoc, ExactPairing.evaluation_coevaluation]
    rw [Functor.Monoidal.map_associator']
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Functor.Monoidal.whiskerRight_δ_μ_assoc, Functor.Monoidal.whiskerLeft_δ_μ_assoc,
      μ_natural_left_assoc, δ_natural_right_assoc]
    rw [key, ← Functor.OplaxMonoidal.oplax_right_unitality,
      ← Functor.LaxMonoidal.left_unitality_assoc]
  coevaluation_evaluation' := by
    have key : ∀ {Z : D} (h : F.obj (𝟙_ C ⊗ Y) ⟶ Z),
        F.map (Y ◁ η_ X Y) ≫ F.map (α_ Y X Y).inv ≫ F.map (ε_ X Y ▷ Y) ≫ h =
          F.map (ρ_ Y).hom ≫ F.map (λ_ Y).inv ≫ h := fun h => by
      simp only [← Functor.map_comp_assoc, ExactPairing.coevaluation_evaluation]
    rw [Functor.Monoidal.map_associator_inv']
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Functor.Monoidal.whiskerRight_δ_μ_assoc, Functor.Monoidal.whiskerLeft_δ_μ_assoc,
      μ_natural_right_assoc, δ_natural_left_assoc]
    rw [key, ← Functor.OplaxMonoidal.oplax_left_unitality,
      ← Functor.LaxMonoidal.right_unitality_assoc]

/-- The coevaluation of the image pairing is the image of the coevaluation. -/
theorem ExactPairing.map_coevaluation (F : C ⥤ D) [F.Monoidal] (X Y : C) [ExactPairing X Y] :
    letI := ExactPairing.map F X Y
    η_ (F.obj X) (F.obj Y) = ε F ≫ F.map (η_ X Y) ≫ δ F X Y :=
  rfl

/-- The evaluation of the image pairing is the image of the evaluation. -/
theorem ExactPairing.map_evaluation (F : C ⥤ D) [F.Monoidal] (X Y : C) [ExactPairing X Y] :
    letI := ExactPairing.map F X Y
    ε_ (F.obj X) (F.obj Y) = μ F Y X ≫ F.map (ε_ X Y) ≫ η F :=
  rfl

/-- **A factorization of the coevaluation exhibits the object as a retract.** Let `Y` be a left
dual of `X`, and suppose the coevaluation `η : 𝟙 ⟶ X ⊗ Y` factors as `coev ≫ f ▷ Y` through
`K ⊗ Y` along a morphism `f : K ⟶ X`. Then `X` is a retract of `K`, the section being

`X ≅ 𝟙 ⊗ X --coev ▷ X--> (K ⊗ Y) ⊗ X ≅ K ⊗ (Y ⊗ X) --K ◁ ε--> K ⊗ 𝟙 ≅ K`,

and the retraction being `f` itself. Only one of the two triangle identities is used, namely
`CategoryTheory.ExactPairing.evaluation_coevaluation`.

This is the formal content of the direct-summand step in the proof of Stacks 0FPD: there the
coevaluation of a pairing in `D(O_X)` is, after restricting to a small enough open, a finite sum
`Σ fᵢ ⊗ gᵢ`, hence factors through `K ⊗ Y` for any subobject `K` of `X` containing the `fᵢ`, and
the source then reads off that `X` is a direct summand of `K`. Nothing about complexes, sheaves
or finiteness enters here — the passage from a factorization to a retract is monoidal yoga. -/
def ExactPairing.retractOfCoevaluationFactors {X Y K : C} [ExactPairing X Y] (f : K ⟶ X)
    (coev : 𝟙_ C ⟶ K ⊗ Y) (hcoev : coev ≫ f ▷ Y = η_ X Y) : Retract X K where
  i := (λ_ X).inv ≫ coev ▷ X ≫ (α_ K Y X).hom ≫ K ◁ ε_ X Y ≫ (ρ_ K).hom
  r := f
  retract := by
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      ← MonoidalCategory.rightUnitor_naturality,
      MonoidalCategory.whisker_exchange_assoc,
      ← MonoidalCategory.associator_naturality_left_assoc,
      ← MonoidalCategory.comp_whiskerRight_assoc, hcoev,
      ExactPairing.evaluation_coevaluation_assoc]
    simp

/-- The retraction of `CategoryTheory.ExactPairing.retractOfCoevaluationFactors` is the given
morphism `f`, so the retract it produces is a retract *along* `f` and not along some other
morphism of the same type. -/
@[simp]
theorem ExactPairing.retractOfCoevaluationFactors_r {X Y K : C} [ExactPairing X Y] (f : K ⟶ X)
    (coev : 𝟙_ C ⟶ K ⊗ Y) (hcoev : coev ≫ f ▷ Y = η_ X Y) :
    (ExactPairing.retractOfCoevaluationFactors f coev hcoev).r = f :=
  rfl

end CategoryTheory

/- Stacks 0FFS: if `Yᵢ` is a left dual of `Xᵢ` then `Y₂ ⊗ Y₁` is a left dual of `X₁ ⊗ X₂`. Mathlib
states this in the opposite index convention, `[ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂]` giving
`ExactPairing (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)`; substituting `X₁ := Y₂`, `Y₁ := X₂`, `X₂ := Y₁`, `Y₂ := X₁`
recovers the Stacks statement verbatim. -/
add_to_stacks 0FFS CategoryTheory.ExactPairing.tensor
