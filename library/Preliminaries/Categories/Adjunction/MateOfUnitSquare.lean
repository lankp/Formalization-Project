/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/MateOfUnitSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Recognising a mate from the square it makes with the two units

Let `adj₁ : L₁ ⊣ R₁` and `adj₂ : L₂ ⊣ R₂` be adjunctions and let

```
      L₁                  R₁
   C --→ D             C ←-- D
 G ↓  ↗  ↓ H         G ↓  ↘  ↓ H
   E --→ F             E ←-- F
      L₂                  R₂
```

be a 2-square `α : G ⋙ L₂ ⟶ L₁ ⋙ H` together with a candidate `β : R₁ ⋙ G ⟶ H ⋙ R₂` for its
mate.  `CategoryTheory.mateEquiv` identifies the two kinds of square, and
`CategoryTheory.mateEquiv_counit` computes the adjoint transpose of a mate; a candidate is
therefore recognised as the mate as soon as the *counit* identity holds.

This file provides the recognition criterion in terms of the two **units** instead: if

`adj₂.unit.app (G.obj c) ≫ R₂.map (α.app c) = G.map (adj₁.unit.app c) ≫ β.app (L₁.obj c)`

for every object `c`, then `β` is the mate of `α`.  Granting that, the counit identity comes out
as a conclusion rather than as a hypothesis.

## Main results

* `CategoryTheory.mateEquiv_eq_of_unit` and `CategoryTheory.mateEquiv_symm_eq_of_unit`: the
  recognition criterion, in both directions of `CategoryTheory.mateEquiv`.

## Implementation notes

The units of two adjunctions are often computable where the counits are not: a left adjoint
built as a composite of a sectionwise construction with a sheafification has a unit which is
read off on sections, while its counit is only characterised by a universal property.  The
criterion here is what lets such an adjunction be fed to the mates correspondence.

The proof is the triangle identity of `adj₁` together with the naturality of `β`: the adjoint
transpose of `α.app (R₁.obj d) ≫ H.map (adj₁.counit.app d)` is `adj₂.unit` followed by `R₂` of
that composite, which the unit identity rewrites into `G.map (adj₁.unit.app (R₁.obj d))`
followed by `β.app (L₁.obj (R₁.obj d)) ≫ R₂.map (H.map (adj₁.counit.app d))`; naturality of `β`
turns the latter into `G.map (R₁.map (adj₁.counit.app d)) ≫ β.app d`, and the triangle identity
collapses the two images under `G` to the identity.
-/

@[expose] public section

open CategoryTheory Category Functor

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory

variable {C : Type u₁} {D : Type u₂} {E : Type u₃} {F : Type u₄}
variable [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E] [Category.{v₄} F]
variable {G G' : C ⥤ E} {H H' : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
variable (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)

/-- **A 2-square whose unit square commutes is the mate.**  If `α : G ⋙ L₂ ⟶ L₁ ⋙ H` and
`β : R₁ ⋙ G ⟶ H ⋙ R₂` satisfy the square made by the units of the two adjunctions, then `β` is
the mate of `α`. -/
theorem mateEquiv_eq_of_unit (α : TwoSquare G L₁ L₂ H) (β : TwoSquare R₁ H G R₂)
    (h : ∀ c : C, adj₂.unit.app (G.obj c) ≫ R₂.map (α.app c) =
      G.map (adj₁.unit.app c) ≫ β.app (L₁.obj c)) :
    mateEquiv adj₁ adj₂ α = β := by
  refine NatTrans.ext (funext fun d => ?_)
  have key : adj₂.unit.app (G.obj (R₁.obj d)) ≫
      R₂.map (α.app (R₁.obj d) ≫ H.map (adj₁.counit.app d)) = β.app d := by
    rw [Functor.map_comp, ← assoc, h (R₁.obj d), assoc]
    have hnat := β.naturality (adj₁.counit.app d)
    dsimp at hnat ⊢
    rw [← hnat, ← Functor.map_comp_assoc, adj₁.right_triangle_components, Functor.map_id, id_comp]
  dsimp [mateEquiv]
  rw [← key]
  simp

end CategoryTheory

end
