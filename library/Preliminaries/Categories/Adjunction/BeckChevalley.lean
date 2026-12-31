/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QcohRestrictEquiv/MateUnitCounit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Units and counits in a square of four adjunctions

Let `Lᵢ ⊣ Rᵢ` be four adjunctions with an isomorphism `R₁ ⋙ R₂ ≅ R₃ ⋙ R₄`. If the Beck–Chevalley
morphism `R₄ ⋙ L₂ ⟶ L₃ ⋙ R₁` is an isomorphism, the unit of `L₄ ⊣ R₄` is one after `L₂` if and only
if the unit of `L₁ ⊣ R₁` is, and likewise for the counits.

## Main definitions

* `CategoryTheory.Adjunction.beckChevalley`: the Beck–Chevalley morphism.
* `CategoryTheory.Adjunction.leftMate`: the isomorphism `L₂ ⋙ L₁ ⟶ L₄ ⋙ L₃`.

## Main results

* `CategoryTheory.Adjunction.isIso_map_unit_iff`, `CategoryTheory.Adjunction.isIso_map_counit_iff`:
  the statements on the units and the counits.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.Adjunction

variable {A : Type u₁} {B : Type u₂} {B' : Type u₃} {E : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} B'] [Category.{v₄} E]
  {L₁ : B ⥤ A} {R₁ : A ⥤ B} {L₂ : E ⥤ B} {R₂ : B ⥤ E}
  {L₃ : B' ⥤ A} {R₃ : A ⥤ B'} {L₄ : E ⥤ B'} {R₄ : B' ⥤ E}

/-- The Beck–Chevalley morphism `R₄ ⋙ L₂ ⟶ L₃ ⋙ R₁` of a square of right adjoints. -/
def beckChevalley (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃) (e : R₁ ⋙ R₂ ≅ R₃ ⋙ R₄) :
    TwoSquare R₄ L₃ L₂ R₁ :=
  (mateEquiv adj₃ adj₂).symm (TwoSquare.mk _ _ _ _ e.inv)

/-- The morphism `L₂ ⋙ L₁ ⟶ L₄ ⋙ L₃` between the left adjoints of the two sides of a square. -/
def leftMate (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃) (adj₄ : L₄ ⊣ R₄)
    (e : R₁ ⋙ R₂ ≅ R₃ ⋙ R₄) : TwoSquare L₂ L₄ L₁ L₃ :=
  (mateEquiv adj₄ adj₁).symm (beckChevalley adj₂ adj₃ e)

/-- The Beck–Chevalley morphism is the composite of the unit of `adj₃`, the isomorphism of the
square and the counit of `adj₂`. -/
theorem beckChevalley_app (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃) (e : R₁ ⋙ R₂ ≅ R₃ ⋙ R₄) (M : B') :
    (beckChevalley adj₂ adj₃ e).app M =
      L₂.map (R₄.map (adj₃.unit.app M)) ≫ L₂.map (e.inv.app (L₃.obj M)) ≫
        adj₂.counit.app (R₁.obj (L₃.obj M)) := by
  simp [beckChevalley, mateEquiv]

/-- The morphism `leftMate` is conjugate to the isomorphism of the square. -/
theorem leftMate_eq (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃) (adj₄ : L₄ ⊣ R₄)
    (e : R₁ ⋙ R₂ ≅ R₃ ⋙ R₄) :
    leftMate adj₁ adj₂ adj₃ adj₄ e =
      (conjugateEquiv (adj₄.comp adj₃) (adj₂.comp adj₁)).symm e.inv :=
  iterated_mateEquiv_conjugateEquiv_symm adj₄ adj₁ adj₂ adj₃ (TwoSquare.mk _ _ _ _ e.inv)

/-- The morphism `leftMate` is an isomorphism. -/
instance isIso_leftMate (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃) (adj₄ : L₄ ⊣ R₄)
    (e : R₁ ⋙ R₂ ≅ R₃ ⋙ R₄) : IsIso (leftMate adj₁ adj₂ adj₃ adj₄ e) := by
  rw [leftMate_eq]
  infer_instance

/-- The image under `L₂` of the unit of `adj₄` is the unit of `adj₁`, up to `beckChevalley` and
`leftMate`. -/
theorem map_unit_comp_beckChevalley (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃)
    (adj₄ : L₄ ⊣ R₄) (e : R₁ ⋙ R₂ ≅ R₃ ⋙ R₄) (G : E) :
    L₂.map (adj₄.unit.app G) ≫ (beckChevalley adj₂ adj₃ e).app (L₄.obj G) =
      adj₁.unit.app (L₂.obj G) ≫ R₁.map ((leftMate adj₁ adj₂ adj₃ adj₄ e).app G) :=
  unit_mateEquiv_symm adj₄ adj₁ (beckChevalley adj₂ adj₃ e) G

/-- The image under `L₃` of the counit of `adj₄` is the counit of `adj₁`, up to `beckChevalley` and
`leftMate`. -/
theorem map_beckChevalley_comp_counit (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃)
    (adj₄ : L₄ ⊣ R₄) (e : R₁ ⋙ R₂ ≅ R₃ ⋙ R₄) (M : B') :
    L₁.map ((beckChevalley adj₂ adj₃ e).app M) ≫ adj₁.counit.app (L₃.obj M) =
      (leftMate adj₁ adj₂ adj₃ adj₄ e).app (R₄.obj M) ≫ L₃.map (adj₄.counit.app M) :=
  mateEquiv_counit_symm adj₄ adj₁ (beckChevalley adj₂ adj₃ e) M

/-- If the Beck–Chevalley morphism is an isomorphism at `L₄.obj G`, the image under `L₂` of the unit
of `adj₄` at `G` is an isomorphism if and only if the unit of `adj₁` at `L₂.obj G` is. -/
theorem isIso_map_unit_iff (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃)
    (adj₄ : L₄ ⊣ R₄) (e : R₁ ⋙ R₂ ≅ R₃ ⋙ R₄) (G : E)
    (hbc : IsIso ((beckChevalley adj₂ adj₃ e).app (L₄.obj G))) :
    IsIso (L₂.map (adj₄.unit.app G)) ↔ IsIso (adj₁.unit.app (L₂.obj G)) := by
  have : IsIso ((leftMate adj₁ adj₂ adj₃ adj₄ e).app G) :=
    inferInstanceAs (IsIso (NatTrans.app (leftMate adj₁ adj₂ adj₃ adj₄ e) G))
  rw [← isIso_comp_right_iff (L₂.map (adj₄.unit.app G)) ((beckChevalley adj₂ adj₃ e).app _),
    map_unit_comp_beckChevalley adj₁ adj₂ adj₃ adj₄ e G, isIso_comp_right_iff]

/-- If the Beck–Chevalley morphism is an isomorphism at `M`, the image under `L₃` of the counit of
`adj₄` at `M` is an isomorphism if and only if the counit of `adj₁` at `L₃.obj M` is. -/
theorem isIso_map_counit_iff (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃)
    (adj₄ : L₄ ⊣ R₄) (e : R₁ ⋙ R₂ ≅ R₃ ⋙ R₄) (M : B')
    (hbc : IsIso ((beckChevalley adj₂ adj₃ e).app M)) :
    IsIso (L₃.map (adj₄.counit.app M)) ↔ IsIso (adj₁.counit.app (L₃.obj M)) := by
  have : IsIso ((leftMate adj₁ adj₂ adj₃ adj₄ e).app (R₄.obj M)) :=
    inferInstanceAs (IsIso (NatTrans.app (leftMate adj₁ adj₂ adj₃ adj₄ e) (R₄.obj M)))
  rw [← isIso_comp_left_iff ((leftMate adj₁ adj₂ adj₃ adj₄ e).app (R₄.obj M))
      (L₃.map (adj₄.counit.app M)),
    ← map_beckChevalley_comp_counit adj₁ adj₂ adj₃ adj₄ e M, isIso_comp_left_iff]

end CategoryTheory.Adjunction
