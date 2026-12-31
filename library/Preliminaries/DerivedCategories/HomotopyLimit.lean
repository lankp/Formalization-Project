/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/HomotopyLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Derived limits in a pretriangulated category

## Main definitions

* `CategoryTheory.Pretriangulated.IsDerivedLimit`: an object `K` is a derived limit of an inverse
  system `(Kₙ)` if there is a distinguished triangle `K ⟶ ∏ Kₙ ⟶ ∏ Kₙ ⟶ K⟦1⟧` whose second map is
  `(kₙ) ↦ (kₙ - f(kₙ₊₁))`.

## Main results

* `CategoryTheory.Pretriangulated.exists_isDerivedLimit`: a derived limit exists if the product
  does.

## References

* [Stacks Project, Tag 08TC](https://stacks.math.columbia.edu/tag/08TC)
-/

@[expose] public section

universe v u

namespace CategoryTheory.Pretriangulated

open Limits

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- An object `K` is a *derived limit*, or *homotopy limit*, of an inverse system `F` of objects
`Kₙ` that have a product if there is a distinguished triangle `K ⟶ ∏ Kₙ ⟶ ∏ Kₙ ⟶ K⟦1⟧` whose second
map is `(kₙ) ↦ (kₙ - f(kₙ₊₁))`. Such an object is unique up to an isomorphism, which is not
unique. -/
@[stacks 08TC]
def IsDerivedLimit (F : ℕᵒᵖ ⥤ D) [HasProduct fun n : ℕ ↦ F.obj ⟨n⟩] (K : D) : Prop :=
  ∃ (p : K ⟶ ∏ᶜ fun n : ℕ ↦ F.obj ⟨n⟩) (δ : (∏ᶜ fun n : ℕ ↦ F.obj ⟨n⟩) ⟶ K⟦(1 : ℤ)⟧),
    Triangle.mk p (Pi.lift fun n : ℕ ↦ Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) n -
      Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) (n + 1) ≫ F.map (homOfLE (Nat.le_succ n)).op) δ ∈
      distTriang D

/-- An inverse system of objects that have a product has a derived limit. -/
theorem exists_isDerivedLimit (F : ℕᵒᵖ ⥤ D) [HasProduct fun n : ℕ ↦ F.obj ⟨n⟩] :
    ∃ K : D, IsDerivedLimit F K :=
  distinguished_cocone_triangle₁ _

end CategoryTheory.Pretriangulated

end
