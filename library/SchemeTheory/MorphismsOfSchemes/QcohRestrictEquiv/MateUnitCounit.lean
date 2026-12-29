/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QcohRestrictEquiv/MateUnitCounit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import SchemeTheory.MorphismsOfSchemes.RestrictionExact.MateFree

/-!
# Units and counits across a square of four adjunctions

Four adjunctions `Lᵢ ⊣ Rᵢ` arranged in a square, with an isomorphism `e : R₁ ⋙ R₂ ≅ R₃ ⋙ R₄`
between the two composite right adjoints, give an isomorphism `L₂ ⋙ L₁ ≅ L₄ ⋙ L₃` between the two
composite left adjoints: that is
`DCAG.CategoryTheory.leftAdjointsCommOfRightAdjointsComm`.  This file supplies the piece that
makes such a square usable on units and counits, namely the comparison
`R₄ ⋙ L₂ ⟶ L₃ ⋙ R₁` in the *mixed* direction and the two identities relating it to the units and
counits of the four adjunctions.

## Main definitions

* `DCAG.CategoryTheory.beckChevalley`: the Beck--Chevalley comparison
  `R₄ ⋙ L₂ ⟶ L₃ ⋙ R₁`, the mate of `e.inv` taken along the two *vertical* adjunctions
  `adj₂` and `adj₃`.
* `DCAG.CategoryTheory.leftMate`: the comparison `L₂ ⋙ L₁ ⟶ L₄ ⋙ L₃`, the mate of the former
  along the two *horizontal* adjunctions `adj₄` and `adj₁`.

## Main results

* `DCAG.CategoryTheory.beckChevalley_app`: the component of the Beck--Chevalley comparison as
  the explicit three-fold composite `unit of adj₃`, `e.inv`, `counit of adj₂`.
* `DCAG.CategoryTheory.isIso_leftMate`: **the left comparison is invertible**, with no
  Beck--Chevalley condition assumed.  The iterated mate of a square all four of whose functors are
  left adjoints is the conjugate of that square, and the conjugate of an isomorphism is an
  isomorphism.
* `DCAG.CategoryTheory.map_unit_comp_beckChevalley` and
  `DCAG.CategoryTheory.map_beckChevalley_comp_counit`: the unit and the counit of `adj₄`,
  transported by `L₂` resp. `L₃`, agree with the unit resp. counit of `adj₁` up to the two
  comparisons.
* `DCAG.CategoryTheory.isIso_map_unit_iff` and
  `DCAG.CategoryTheory.isIso_map_counit_iff`: **invertibility transfers**, in both directions,
  as soon as the Beck--Chevalley comparison is invertible at the object in question.  This is the
  only remaining hypothesis: everything else here is unconditional.

## Route

Mathlib's `CategoryTheory.mateEquiv` is the bijection
`(G ⋙ L' ⟶ L ⋙ H) ≃ (R ⋙ G ⟶ H ⋙ R')` for two adjunctions `L ⊣ R`, `L' ⊣ R'`, and
`CategoryTheory.unit_mateEquiv_symm` and `CategoryTheory.mateEquiv_counit_symm` are exactly the
two identities wanted, once the right instantiation is found.  Writing the square so that the two
restrictions are the *vertical* functors and the two direct images the *horizontal* ones, the
comparison needed is the mate of `e.inv` along the verticals, and its own mate along the
horizontals is the left comparison.

Invertibility of that second mate is `CategoryTheory.iterated_mateEquiv_conjugateEquiv_symm`: the
iterated mate of a square of left adjoints is the `CategoryTheory.conjugateEquiv` of the square,
and `CategoryTheory.conjugateEquiv_symm_iso` makes the conjugate of an isomorphism invertible.
That is why no Beck--Chevalley condition enters on the left.

The identification with `leftAdjointsCommOfRightAdjointsComm` is by uniqueness: both are
morphisms out of the left adjoint `L₂ ⋙ L₁`, so
`CategoryTheory.Adjunction.homEquiv` is injective on them, and
`CategoryTheory.unit_conjugateEquiv_symm` and
`CategoryTheory.Adjunction.unit_leftAdjointUniq_hom_app` compute both images.  The two differ by
conjugating a map by `e`, which is naturality of `e.hom`.

## What is not done

**Nothing here is about [Stacks, Tag 01SB] and no `stacks` attribute is attached**; this is pure
category theory.  What it does *not* supply is invertibility of
`DCAG.CategoryTheory.beckChevalley` itself, which is a genuine Beck--Chevalley condition and
false for a general square.  For the square that Tag 01SB needs it is proved in
`library/SchemeTheory/MorphismsOfSchemes/QcohRestrictEquiv/PushforwardRestrict.lean`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace DCAG.CategoryTheory

variable {A : Type u₁} {B : Type u₂} {B' : Type u₃} {E : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} B'] [Category.{v₄} E]
  {L₁ : B ⥤ A} {R₁ : A ⥤ B} {L₂ : E ⥤ B} {R₂ : B ⥤ E}
  {L₃ : B' ⥤ A} {R₃ : A ⥤ B'} {L₄ : E ⥤ B'} {R₄ : B' ⥤ E}

/-- The Beck--Chevalley comparison `R₄ ⋙ L₂ ⟶ L₃ ⋙ R₁` attached to a commuting square of right
adjoints: the mate of `e.inv` along the two vertical adjunctions. -/
def beckChevalley (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃) (e : R₁ ⋙ R₂ ≅ R₃ ⋙ R₄) :
    TwoSquare R₄ L₃ L₂ R₁ :=
  (mateEquiv adj₃ adj₂).symm (TwoSquare.mk _ _ _ _ e.inv)

/-- The comparison `L₂ ⋙ L₁ ⟶ L₄ ⋙ L₃` of the two composite left adjoints: the mate of
`DCAG.CategoryTheory.beckChevalley` along the two horizontal adjunctions. -/
def leftMate (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃) (adj₄ : L₄ ⊣ R₄)
    (e : R₁ ⋙ R₂ ≅ R₃ ⋙ R₄) : TwoSquare L₂ L₄ L₁ L₃ :=
  (mateEquiv adj₄ adj₁).symm (beckChevalley adj₂ adj₃ e)

/-- The component of the Beck--Chevalley comparison: the unit of `adj₃`, then `e.inv`, then the
counit of `adj₂`. -/
theorem beckChevalley_app (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃) (e : R₁ ⋙ R₂ ≅ R₃ ⋙ R₄) (M : B') :
    (beckChevalley adj₂ adj₃ e).app M =
      L₂.map (R₄.map (adj₃.unit.app M)) ≫ L₂.map (e.inv.app (L₃.obj M)) ≫
        adj₂.counit.app (R₁.obj (L₃.obj M)) := by
  simp [beckChevalley, mateEquiv]

/-- The left comparison is the `CategoryTheory.conjugateEquiv` of `e.inv` for the two composite
adjunctions. -/
theorem leftMate_eq (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃) (adj₄ : L₄ ⊣ R₄)
    (e : R₁ ⋙ R₂ ≅ R₃ ⋙ R₄) :
    leftMate adj₁ adj₂ adj₃ adj₄ e =
      (conjugateEquiv (adj₄.comp adj₃) (adj₂.comp adj₁)).symm e.inv :=
  iterated_mateEquiv_conjugateEquiv_symm adj₄ adj₁ adj₂ adj₃ (TwoSquare.mk _ _ _ _ e.inv)

/-- **The comparison of the two composite left adjoints is invertible**, with no Beck--Chevalley
condition: it is the conjugate of the isomorphism `e.inv`. -/
instance isIso_leftMate (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃) (adj₄ : L₄ ⊣ R₄)
    (e : R₁ ⋙ R₂ ≅ R₃ ⋙ R₄) : IsIso (leftMate adj₁ adj₂ adj₃ adj₄ e) := by
  rw [leftMate_eq]
  infer_instance

/-- **The unit of `adj₄`, restricted by `L₂`, is the unit of `adj₁` up to the two comparisons.** -/
theorem map_unit_comp_beckChevalley (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃)
    (adj₄ : L₄ ⊣ R₄) (e : R₁ ⋙ R₂ ≅ R₃ ⋙ R₄) (G : E) :
    L₂.map (adj₄.unit.app G) ≫ (beckChevalley adj₂ adj₃ e).app (L₄.obj G) =
      adj₁.unit.app (L₂.obj G) ≫ R₁.map ((leftMate adj₁ adj₂ adj₃ adj₄ e).app G) :=
  unit_mateEquiv_symm adj₄ adj₁ (beckChevalley adj₂ adj₃ e) G

/-- **The counit of `adj₄`, restricted by `L₃`, is the counit of `adj₁` up to the two
comparisons.** -/
theorem map_beckChevalley_comp_counit (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃)
    (adj₄ : L₄ ⊣ R₄) (e : R₁ ⋙ R₂ ≅ R₃ ⋙ R₄) (M : B') :
    L₁.map ((beckChevalley adj₂ adj₃ e).app M) ≫ adj₁.counit.app (L₃.obj M) =
      (leftMate adj₁ adj₂ adj₃ adj₄ e).app (R₄.obj M) ≫ L₃.map (adj₄.counit.app M) :=
  mateEquiv_counit_symm adj₄ adj₁ (beckChevalley adj₂ adj₃ e) M

/-- **Invertibility of the unit transfers across the square**, in both directions, as soon as the
Beck--Chevalley comparison is invertible at the object concerned. -/
theorem isIso_map_unit_iff (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃)
    (adj₄ : L₄ ⊣ R₄) (e : R₁ ⋙ R₂ ≅ R₃ ⋙ R₄) (G : E)
    (hbc : IsIso ((beckChevalley adj₂ adj₃ e).app (L₄.obj G))) :
    IsIso (L₂.map (adj₄.unit.app G)) ↔ IsIso (adj₁.unit.app (L₂.obj G)) := by
  have : IsIso ((leftMate adj₁ adj₂ adj₃ adj₄ e).app G) :=
    inferInstanceAs (IsIso (NatTrans.app (leftMate adj₁ adj₂ adj₃ adj₄ e) G))
  rw [← isIso_comp_right_iff (L₂.map (adj₄.unit.app G)) ((beckChevalley adj₂ adj₃ e).app _),
    map_unit_comp_beckChevalley adj₁ adj₂ adj₃ adj₄ e G, isIso_comp_right_iff]

/-- **Invertibility of the counit transfers across the square**, in both directions, as soon as
the Beck--Chevalley comparison is invertible at the object concerned. -/
theorem isIso_map_counit_iff (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃)
    (adj₄ : L₄ ⊣ R₄) (e : R₁ ⋙ R₂ ≅ R₃ ⋙ R₄) (M : B')
    (hbc : IsIso ((beckChevalley adj₂ adj₃ e).app M)) :
    IsIso (L₃.map (adj₄.counit.app M)) ↔ IsIso (adj₁.counit.app (L₃.obj M)) := by
  have : IsIso ((leftMate adj₁ adj₂ adj₃ adj₄ e).app (R₄.obj M)) :=
    inferInstanceAs (IsIso (NatTrans.app (leftMate adj₁ adj₂ adj₃ adj₄ e) (R₄.obj M)))
  rw [← isIso_comp_left_iff ((leftMate adj₁ adj₂ adj₃ adj₄ e).app (R₄.obj M))
      (L₃.map (adj₄.counit.app M)),
    ← map_beckChevalley_comp_counit adj₁ adj₂ adj₃ adj₄ e M, isIso_comp_left_iff]

end DCAG.CategoryTheory

end
