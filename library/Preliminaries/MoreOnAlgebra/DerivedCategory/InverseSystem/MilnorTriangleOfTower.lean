/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/InverseSystem/MilnorTriangleOfTower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Preliminaries.DerivedCategories.HomotopyLimit

/-!
# The Milnor triangle of a derived limit

Let `T` be an inverse system indexed by `ℕ` in a pretriangulated category, and let `X` be an object
with a compatible family of morphisms `c_n : X ⟶ T_n`. If `X` maps isomorphically to every derived
limit of `T`, then there is a distinguished triangle `X ⟶ ∏ T_n ⟶ ∏ T_n ⟶ X⟦1⟧` whose second
morphism has the components `π_n - π_{n+1} ≫ f_n`, where `f_n : T_{n+1} ⟶ T_n`.

## Main results

* `DCAG.InverseSystem.exists_distTriang_milnor_of_isIso`: the statement above.

## References

* [Stacks Project, Tag 0D6M](https://stacks.math.columbia.edu/tag/0D6M)
* [Stacks Project, Tag 0BKZ](https://stacks.math.columbia.edu/tag/0BKZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DCAG.InverseSystem

universe v u

section Cone

variable {D : Type u} [Category.{v} D]

/-- A family of morphisms to the terms of an inverse system that is compatible with the maps from
`n + 1` to `n` is compatible with all maps of the system. -/
theorem comp_map_of_comp_map_succ {T : ℕᵒᵖ ⥤ D} {X : D} (c : ∀ n : ℕ, X ⟶ T.obj ⟨n⟩)
    (hc : ∀ n : ℕ, c (n + 1) ≫ T.map (homOfLE (Nat.le_succ n)).op = c n)
    {j k : ℕᵒᵖ} (φ : j ⟶ k) : c j.unop ≫ T.map φ = c k.unop := by
  let α : (Functor.const ℕᵒᵖ).obj X ⟶ T :=
    NatTrans.ofOpSequence c (fun n ↦ by simpa using (hc n).symm)
  simpa [α] using (α.naturality φ).symm

end Cone

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Let `c_n : X ⟶ T_n` be a compatible family. If every morphism from `X` to a derived limit of `T`
that induces it is an isomorphism, then `X` with the morphism `(c_n)` is the first object of a
distinguished triangle on the endomorphism of `∏ T_n` with the components `π_n - π_{n+1} ≫ f_n`. -/
theorem exists_distTriang_milnor_of_isIso (T : ℕᵒᵖ ⥤ D)
    [HasProduct fun n : ℕ ↦ T.obj ⟨n⟩] {X : D} (c : ∀ n : ℕ, X ⟶ T.obj ⟨n⟩)
    (hc : ∀ n : ℕ, c (n + 1) ≫ T.map (homOfLE (Nat.le_succ n)).op = c n)
    (hconv : ∀ (L : D) (f : X ⟶ L) (p : L ⟶ ∏ᶜ fun n : ℕ ↦ T.obj ⟨n⟩)
      (δ : (∏ᶜ fun n : ℕ ↦ T.obj ⟨n⟩) ⟶ L⟦(1 : ℤ)⟧),
      Triangle.mk p (Pi.lift fun n : ℕ ↦ Pi.π (fun n : ℕ ↦ T.obj ⟨n⟩) n -
        Pi.π (fun n : ℕ ↦ T.obj ⟨n⟩) (n + 1) ≫ T.map (homOfLE (Nat.le_succ n)).op) δ ∈
          distTriang D →
        (∀ n : ℕ, f ≫ p ≫ Pi.π (fun n : ℕ ↦ T.obj ⟨n⟩) n = c n) → IsIso f) :
    ∃ δ, Triangle.mk (Pi.lift c) (Pi.lift fun n : ℕ ↦ Pi.π (fun n : ℕ ↦ T.obj ⟨n⟩) n -
      Pi.π (fun n : ℕ ↦ T.obj ⟨n⟩) (n + 1) ≫ T.map (homOfLE (Nat.le_succ n)).op) δ ∈
        distTriang D := by
  obtain ⟨L, p, δ, hδ⟩ := exists_isDerivedLimit T
  set d : (∏ᶜ fun n : ℕ ↦ T.obj ⟨n⟩) ⟶ ∏ᶜ fun n : ℕ ↦ T.obj ⟨n⟩ :=
    Pi.lift fun n : ℕ ↦ Pi.π (fun n : ℕ ↦ T.obj ⟨n⟩) n -
      Pi.π (fun n : ℕ ↦ T.obj ⟨n⟩) (n + 1) ≫ T.map (homOfLE (Nat.le_succ n)).op with hd_def
  have hw : (Pi.lift c) ≫ d = 0 := by
    refine Pi.hom_ext _ _ fun n ↦ ?_
    rw [Category.assoc, hd_def, Pi.lift_comp_π, Preadditive.comp_sub, Pi.lift_comp_π,
      ← Category.assoc, Pi.lift_comp_π, hc n, sub_self, zero_comp]
  obtain ⟨f, hf⟩ := (Triangle.mk p d δ).coyoneda_exact₂ hδ (Pi.lift c) hw
  have hf' : Pi.lift c = f ≫ p := hf
  have hiso : IsIso f := by
    refine hconv L f p δ hδ fun n ↦ ?_
    have h := congrArg (fun g : X ⟶ ∏ᶜ fun n : ℕ ↦ T.obj ⟨n⟩ ↦
      g ≫ Pi.π (fun n : ℕ ↦ T.obj ⟨n⟩) n) hf'
    simpa [Category.assoc] using h.symm
  have := hiso
  refine ⟨δ ≫ (shiftFunctor D (1 : ℤ)).map (inv f), ?_⟩
  have hd : Triangle.mk (f ≫ p) d (δ ≫ (shiftFunctor D (1 : ℤ)).map (inv f)) ∈
      distTriang D :=
    isomorphic_distinguished _ hδ _
      (Triangle.isoMk _ _ (asIso f) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp))
  rwa [← hf'] at hd

end DCAG.InverseSystem
