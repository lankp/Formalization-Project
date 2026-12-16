/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# The unit and counit squares of a pair of mates

For adjunctions `adj₁ : L₁ ⊣ R₁`, `adj₂ : L₂ ⊣ R₂` and a 2-cell `α : R₁ ⋙ G ⟶ H ⋙ R₂` with left
mate `λ = (mateEquiv adj₁ adj₂).symm α`, the units and counits satisfy
`G(η₁) ≫ α L₁ = η₂ G ≫ R₂(λ)` and `L₂(α) ≫ ε₂ H = λ R₁ ≫ H(ε₁)` (Mathlib's `unit_mateEquiv_symm`,
`mateEquiv_counit_symm`).  `Adjunction.MateUnitCounitSquares` bundles the two squares as a
structure with one field per square (`unit_comp`, `counit_comp`), so that an instance of it at
concrete adjunctions takes every category structure from the types of the adjunctions and of `α`.

## Main definitions

* `CategoryTheory.Adjunction.MateUnitCounitSquares adj₁ adj₂ α`: the two squares.

## Main results

* `CategoryTheory.Adjunction.mateUnitCounitSquares`: they hold.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  Lemma 7.4 (`lem:morph_adj`) and Remark 10.7 (`rem:ff_descent`).
-/

namespace CategoryTheory.Adjunction

variable {C D E F : Type*} [Category C] [Category D] [Category E] [Category F]
  {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}

/-- **The unit and counit squares of the mates `α` and `(mateEquiv adj₁ adj₂).symm α`**, for
`α : R₁ ⋙ G ⟶ H ⋙ R₂` with left mate `λ`. -/
structure MateUnitCounitSquares (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : TwoSquare R₁ H G R₂) :
    Prop where
  /-- The unit square: `G(η₁_c) ≫ α_{L₁c} = η₂_{Gc} ≫ R₂(λ_c)`. -/
  unit_comp (c : C) : G.map (adj₁.unit.app c) ≫ α.app (L₁.obj c) =
    adj₂.unit.app (G.obj c) ≫ R₂.map (((mateEquiv adj₁ adj₂).symm α).app c)
  /-- The counit square: `L₂(α_d) ≫ ε₂_{Hd} = λ_{R₁d} ≫ H(ε₁_d)`. -/
  counit_comp (d : D) : L₂.map (α.app d) ≫ adj₂.counit.app (H.obj d) =
    ((mateEquiv adj₁ adj₂).symm α).app (R₁.obj d) ≫ H.map (adj₁.counit.app d)

/-- The unit and counit squares of a pair of mates commute (Mathlib's `unit_mateEquiv_symm` and
`mateEquiv_counit_symm`). -/
theorem mateUnitCounitSquares (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : TwoSquare R₁ H G R₂) :
    MateUnitCounitSquares adj₁ adj₂ α :=
  ⟨fun c => unit_mateEquiv_symm adj₁ adj₂ α c, fun d => mateEquiv_counit_symm adj₁ adj₂ α d⟩

end CategoryTheory.Adjunction
