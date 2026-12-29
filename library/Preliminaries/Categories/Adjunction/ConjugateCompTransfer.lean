/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/ConjugateCompTransfer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates

/-!
# Two systems of adjunctions with the same left adjoints, and their composition comparisons

Let `L₁ : C₀ ⥤ C₁` and `L₂ : C₁ ⥤ C₂` be two composable functors and let `L : C₀ ⥤ C₂` be a
third one together with an isomorphism `ι : L₁ ⋙ L₂ ≅ L`.  Suppose each of the three has *two*
right adjoints — `P₁, Q₁` for `L₁`, `P₂, Q₂` for `L₂` and `P, Q` for `L` — and suppose each of
the two systems has a composition comparison of its right adjoints, `cP : P₂ ⋙ P₁ ≅ P` and
`cQ : Q₂ ⋙ Q₁ ≅ Q`.

The two systems are compared by uniqueness of a right adjoint:
`CategoryTheory.Adjunction.rightAdjointUniq` gives `P₁ ≅ Q₁`, `P₂ ≅ Q₂` and `P ≅ Q`.  This file
proves that **the adjunction of the `Q`-system at `L` is the composite of its two factors read
through `cQ` if and only if the square of those three comparisons against `cP` and `cQ`
commutes**, provided the same is true of the `P`-system.

The point of the equivalence is that it holds in *both* directions, so it tells a consumer two
things at once.  Read forwards it transfers a composition law: if the square commutes, the
`Q`-system composes as the `P`-system does.  Read backwards it says that the square is not an
independent statement — it is the composition law itself, rewritten.  A development that owns a
concrete composition law for one system and wants it for another must therefore identify the
comparisons of right adjoints by some means *other* than uniqueness of a right adjoint; using
`CategoryTheory.Adjunction.rightAdjointUniq` for them reduces the square to the very law it was
meant to supply.

## Main results

* `DCAG.CategoryTheory.conjugateEquiv_ofNatIsoRight_hom`,
  `DCAG.CategoryTheory.conjugateEquiv_ofNatIsoRight_right` and
  `DCAG.CategoryTheory.conjugateEquiv_ofNatIsoRight_left`: the three missing entries of the
  conjugate calculus for `CategoryTheory.Adjunction.ofNatIsoRight`, companions of the
  `ofNatIsoLeft` ones in
  `StacksFrontier/CategoryTheory/Adjunction/ConjugateOfNatIsoLeft.lean`.

## Implementation notes

Everything is the conjugate calculus — `CategoryTheory.conjugateEquiv_comp`,
`CategoryTheory.conjugateEquiv_whiskerLeft`, `CategoryTheory.conjugateEquiv_whiskerRight` and
the transport lemmas — together with the one observation that makes the equivalence an
equivalence rather than an implication: for a fixed `a : L ⊣ P`, the assignment
`b ↦ CategoryTheory.conjugateEquiv a b (𝟙 L)` is injective on adjunctions `L ⊣ Q`, because
`CategoryTheory.unit_conjugateEquiv` recovers the unit of `b` from it.

No composition comparison is assumed to be canonical in any sense: `cP` and `cQ` are arbitrary
isomorphisms, and the hypothesis on the `P`-system is an equation between adjunctions, not a
property of `cP`.
-/

@[expose] public section

open CategoryTheory

universe v₀ v₁ v₂ u₀ u₁ u₂

namespace DCAG.CategoryTheory

variable {C₀ : Type u₀} {C₁ : Type u₁} {C₂ : Type u₂}
  [Category.{v₀} C₀] [Category.{v₁} C₁] [Category.{v₂} C₂]

/-! ### The conjugate calculus for a change of the right adjoint -/

section OfNatIsoRight

variable {L L' : C₀ ⥤ C₁} {R R' : C₁ ⥤ C₀} {T T' : C₁ ⥤ C₀}

/-- **Changing the right adjoint of an adjunction along an isomorphism `e : R ≅ R'` has `e.hom`
as the conjugate of the identity of the left adjoint**, the original adjunction being taken
first.  This is the companion of `DCAG.CategoryTheory.conjugateEquiv_ofNatIsoRight_id`, where
the transported adjunction is taken first and the conjugate is `e.inv`. -/
theorem conjugateEquiv_ofNatIsoRight_hom (adj : L ⊣ R) (e : R ≅ R') :
    conjugateEquiv adj (adj.ofNatIsoRight e) (𝟙 L) = e.hom := by
  have h := conjugateEquiv_comm adj (adj.ofNatIsoRight e) (α := 𝟙 L) (β := 𝟙 L)
    (Category.comp_id _)
  rw [conjugateEquiv_ofNatIsoRight_id] at h
  exact ((Iso.comp_inv_eq e).mp h).trans (Category.id_comp _)

/-- Changing the right adjoint of the *second* adjunction of a conjugate composes the conjugate
with `e.hom`. -/
theorem conjugateEquiv_ofNatIsoRight_right (adj₁ : L ⊣ R) (adj₂ : L' ⊣ T) (e : T ≅ T')
    (α : L' ⟶ L) :
    conjugateEquiv adj₁ (adj₂.ofNatIsoRight e) α = conjugateEquiv adj₁ adj₂ α ≫ e.hom := by
  have h := conjugateEquiv_comp adj₁ adj₂ (adj₂.ofNatIsoRight e) α (𝟙 L')
  rw [conjugateEquiv_ofNatIsoRight_hom, Category.id_comp] at h
  exact h.symm

/-- Changing the right adjoint of the *first* adjunction of a conjugate precomposes the
conjugate with `e.inv`. -/
theorem conjugateEquiv_ofNatIsoRight_left (adj₁ : L ⊣ R) (e : R ≅ R') (adj₂ : L' ⊣ T)
    (α : L' ⟶ L) :
    conjugateEquiv (adj₁.ofNatIsoRight e) adj₂ α = e.inv ≫ conjugateEquiv adj₁ adj₂ α := by
  have h := conjugateEquiv_comp (adj₁.ofNatIsoRight e) adj₁ adj₂ (𝟙 L) α
  rw [conjugateEquiv_ofNatIsoRight_id, Category.comp_id] at h
  exact h.symm

end OfNatIsoRight

end DCAG.CategoryTheory

end
