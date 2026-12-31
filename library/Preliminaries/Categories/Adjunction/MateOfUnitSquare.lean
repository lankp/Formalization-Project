/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/MateOfUnitSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Recognising a mate by the units

For adjunctions `L₁ ⊣ R₁` and `L₂ ⊣ R₂`, a 2-cell `β : R₁ ⋙ G ⟶ H ⋙ R₂` is the mate of
`α : G ⋙ L₂ ⟶ L₁ ⋙ H` if `α` and `β` make the square of the two units commute. -/

@[expose] public section

open CategoryTheory Category Functor

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory

variable {C : Type u₁} {D : Type u₂} {E : Type u₃} {F : Type u₄}
variable [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E] [Category.{v₄} F]
variable {G G' : C ⥤ E} {H H' : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
variable (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)

/-- If `α : G ⋙ L₂ ⟶ L₁ ⋙ H` and
`β : R₁ ⋙ G ⟶ H ⋙ R₂` satisfy the square made by the units of the two adjunctions, then `β` is
the mate of `α`. -/
theorem mateEquiv_eq_of_unit (α : TwoSquare G L₁ L₂ H) (β : TwoSquare R₁ H G R₂)
    (h : ∀ c : C, adj₂.unit.app (G.obj c) ≫ R₂.map (α.app c) =
      G.map (adj₁.unit.app c) ≫ β.app (L₁.obj c)) :
    mateEquiv adj₁ adj₂ α = β := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  have key : adj₂.unit.app (G.obj (R₁.obj d)) ≫
      R₂.map (α.app (R₁.obj d) ≫ H.map (adj₁.counit.app d)) = β.app d := by
    rw [Functor.map_comp, ← assoc, h (R₁.obj d), assoc]
    have hnat := β.naturality (adj₁.counit.app d)
    dsimp at hnat ⊢
    rw [← hnat, ← Functor.map_comp_assoc, adj₁.right_triangle_components, Functor.map_id, id_comp]
  dsimp [mateEquiv]
  rw [← key]
  simp

/-- **A 2-square whose unit square commutes is the mate**, in the direction that produces the
square over the left adjoints from the square over the right adjoints. -/
theorem mateEquiv_symm_eq_of_unit (α : TwoSquare G L₁ L₂ H) (β : TwoSquare R₁ H G R₂)
    (h : ∀ c : C, adj₂.unit.app (G.obj c) ≫ R₂.map (α.app c) =
      G.map (adj₁.unit.app c) ≫ β.app (L₁.obj c)) :
    (mateEquiv adj₁ adj₂).symm β = α := by
  rw [← mateEquiv_eq_of_unit adj₁ adj₂ α β h, Equiv.symm_apply_apply]

/-- **The counit identity for a pair of 2-squares whose unit square commutes.**  The adjoint
transpose under `adj₂` of a component of `β` is the corresponding component of `α` followed by
the image under `H` of the counit of `adj₁`.

This is `CategoryTheory.mateEquiv_counit_symm` with the mate identified by
`CategoryTheory.mateEquiv_symm_eq_of_unit`. -/
theorem map_counit_comp_of_unit (α : TwoSquare G L₁ L₂ H) (β : TwoSquare R₁ H G R₂)
    (h : ∀ c : C, adj₂.unit.app (G.obj c) ≫ R₂.map (α.app c) =
      G.map (adj₁.unit.app c) ≫ β.app (L₁.obj c)) (d : D) :
    L₂.map (β.app d) ≫ adj₂.counit.app (H.obj d) =
      α.app (R₁.obj d) ≫ H.map (adj₁.counit.app d) := by
  rw [mateEquiv_counit_symm adj₁ adj₂ β d, mateEquiv_symm_eq_of_unit adj₁ adj₂ α β h]

/-! ### The unit identity transposed -/

/-- **The unit identity, transposed across `adj₂`.**  Both of its sides are morphisms into
`R₂.obj (H.obj (L₁.obj c))`, so the identity is equivalent to the equality of their adjoint
transposes; and the transpose of the left-hand side is `α.app c` itself, because the left-hand
side *is* the transpose of `α.app c`.

What this buys is that the unit of `adj₂` no longer occurs: the restated identity mentions only
`α`, the unit of `adj₁`, `β` and the **counit** of `adj₂`.  When — as for the derived
extension-of-scalars adjunction — the counit is computed on a distinguished family of objects
and the unit is not, this is the form to work with. -/
theorem unit_square_iff_transpose (α : TwoSquare G L₁ L₂ H) (β : TwoSquare R₁ H G R₂) (c : C) :
    (adj₂.unit.app (G.obj c) ≫ R₂.map (α.app c) =
        G.map (adj₁.unit.app c) ≫ β.app (L₁.obj c)) ↔
      α.app c = L₂.map (G.map (adj₁.unit.app c) ≫ β.app (L₁.obj c)) ≫
        adj₂.counit.app (H.obj (L₁.obj c)) := by
  have hL : adj₂.homEquiv (G.obj c) (H.obj (L₁.obj c)) (α.app c) =
      adj₂.unit.app (G.obj c) ≫ R₂.map (α.app c) :=
    adj₂.homEquiv_unit _ _ _
  have hR : (adj₂.homEquiv (G.obj c) (H.obj (L₁.obj c))).symm
        (G.map (adj₁.unit.app c) ≫ β.app (L₁.obj c)) =
      L₂.map (G.map (adj₁.unit.app c) ≫ β.app (L₁.obj c)) ≫
        adj₂.counit.app (H.obj (L₁.obj c)) :=
    adj₂.homEquiv_counit _ _ _
  constructor
  · intro h
    rw [← hR, ← hL.trans h, Equiv.symm_apply_apply]
  · intro h
    rw [← hL, h, ← hR, Equiv.apply_symm_apply]

/-! ### Checking the unit identity at representatives -/

/-- **Both sides of the unit identity are natural in the object**, so the identity transports
along an isomorphism `e : c ≅ c'`: if it holds at `c` it holds at `c'`.

Each side is a component of a natural transformation `G ⟶ L₁ ⋙ H ⋙ R₂` — on the left the unit
of `adj₂` followed by `R₂` of `α`, on the right `G` of the unit of `adj₁` followed by `β` — and
`G.map e.hom` is invertible, so the two naturality squares carry the equation across. -/
theorem unit_square_of_iso (α : TwoSquare G L₁ L₂ H) (β : TwoSquare R₁ H G R₂) {c c' : C}
    (e : c ≅ c')
    (h : adj₂.unit.app (G.obj c) ≫ R₂.map (α.app c) =
      G.map (adj₁.unit.app c) ≫ β.app (L₁.obj c)) :
    adj₂.unit.app (G.obj c') ≫ R₂.map (α.app c') =
      G.map (adj₁.unit.app c') ≫ β.app (L₁.obj c') := by
  have hu₁ : e.hom ≫ adj₁.unit.app c' = adj₁.unit.app c ≫ R₁.map (L₁.map e.hom) :=
    adj₁.unit.naturality e.hom
  have hu₂ : G.map e.hom ≫ adj₂.unit.app (G.obj c') =
      adj₂.unit.app (G.obj c) ≫ R₂.map (L₂.map (G.map e.hom)) :=
    adj₂.unit.naturality (G.map e.hom)
  have hα : L₂.map (G.map e.hom) ≫ α.app c' = α.app c ≫ H.map (L₁.map e.hom) :=
    α.naturality e.hom
  have hβ : G.map (R₁.map (L₁.map e.hom)) ≫ β.app (L₁.obj c') =
      β.app (L₁.obj c) ≫ R₂.map (H.map (L₁.map e.hom)) :=
    β.naturality (L₁.map e.hom)
  have hleft : G.map e.hom ≫ adj₂.unit.app (G.obj c') ≫ R₂.map (α.app c') =
      (adj₂.unit.app (G.obj c) ≫ R₂.map (α.app c)) ≫ R₂.map (H.map (L₁.map e.hom)) := by
    rw [← assoc, hu₂, assoc, ← R₂.map_comp, hα, R₂.map_comp, assoc]
  have hright : G.map e.hom ≫ G.map (adj₁.unit.app c') ≫ β.app (L₁.obj c') =
      (G.map (adj₁.unit.app c) ≫ β.app (L₁.obj c)) ≫ R₂.map (H.map (L₁.map e.hom)) := by
    rw [← G.map_comp_assoc, hu₁, G.map_comp_assoc, hβ, assoc]
  have : IsIso (G.map e.hom) := (G.mapIso e).isIso_hom
  rw [← cancel_epi (G.map e.hom), hleft, hright, h]

/-- **The unit identity holds everywhere as soon as it holds at representatives.**  If every
object of `C` is isomorphic to one satisfying `S`, then the unit identity at the objects
satisfying `S` already gives it at every object, and so by
`CategoryTheory.mateEquiv_eq_of_unit` identifies `β` as the mate of `α`.

This is how a mate identification whose two sides can only be computed at a restricted family —
localized complexes, or K-flat ones — is extended to the whole category. -/
theorem unit_square_of_representatives (α : TwoSquare G L₁ L₂ H) (β : TwoSquare R₁ H G R₂)
    (S : C → Prop) (hS : ∀ c : C, ∃ s : C, S s ∧ Nonempty (s ≅ c))
    (h : ∀ s : C, S s → adj₂.unit.app (G.obj s) ≫ R₂.map (α.app s) =
      G.map (adj₁.unit.app s) ≫ β.app (L₁.obj s)) (c : C) :
    adj₂.unit.app (G.obj c) ≫ R₂.map (α.app c) =
      G.map (adj₁.unit.app c) ≫ β.app (L₁.obj c) := by
  obtain ⟨s, hs, ⟨e⟩⟩ := hS c
  exact unit_square_of_iso adj₁ adj₂ α β e (h s hs)

end CategoryTheory

end
