/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/SequentialPostnikovSystems.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Preliminaries.DerivedCategories.HomotopyColimit
public import Preliminaries.DerivedCategories.PostnikovSystems

/-!
# Postnikov systems of infinite complexes

Let `⋯ ⟶ X₂ ⟶ X₁ ⟶ X₀` be a complex in a pretriangulated category. A sequential Postnikov system
consists of objects `Yₙ` with `Y₀ ≅ X₀` and distinguished triangles `Yₙ₊₁ ⟶ Xₙ₊₁ ⟶ Yₙ ⟶ Yₙ₊₁⟦1⟧`
such that `Xₙ₊₁ ⟶ Yₙ ⟶ Xₙ` is the differential. The connecting morphisms give a sequence
`n ↦ Yₙ⟦n⟧`. Its homotopy colimit is the totalization of the complex.

## Main definitions

* `CategoryTheory.Triangulated.SequentialPostnikovSystem`: a sequential Postnikov system.
* `CategoryTheory.Triangulated.SequentialPostnikovSystem.sequence`: the sequence `n ↦ Yₙ⟦n⟧`.
* `CategoryTheory.Triangulated.SequentialPostnikovSystem.truncate`,
  `CategoryTheory.Triangulated.SequentialPostnikovSystem.map`: the Postnikov system of a truncation,
  and the image under an exact functor.

## Main results

* `CategoryTheory.Triangulated.nonempty_sequentialPostnikovSystem`: a sequential Postnikov system
  exists if all morphisms `Xᵢ⟦t⟧ ⟶ Xⱼ` with `t > 0` are zero.

## References

* [Stacks Project, Tag 090Z](https://stacks.math.columbia.edu/tag/090Z)
* [Stacks Project, Tag 0D83](https://stacks.math.columbia.edu/tag/0D83)
* [Stacks Project, Tag 0D9I](https://stacks.math.columbia.edu/tag/0D9I)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Pretriangulated
open scoped Simplicial

universe v u v' u'

namespace CategoryTheory.Triangulated

/-! ### Sequential Postnikov systems -/

section Defs

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ t : ℤ, (shiftFunctor D t).Additive] [Pretriangulated D]

/-- A sequential Postnikov system for a complex `⋯ ⟶ X₂ ⟶ X₁ ⟶ X₀`: objects `Yₙ` with morphisms
`Yₙ ⟶ Xₙ`, the one for `n = 0` an isomorphism, and distinguished triangles
`Yₙ₊₁ ⟶ Xₙ₊₁ ⟶ Yₙ ⟶ Yₙ₊₁⟦1⟧` such that `Xₙ₊₁ ⟶ Yₙ ⟶ Xₙ` is the differential. -/
structure SequentialPostnikovSystem (X : ℕ → D) (d : ∀ n, X (n + 1) ⟶ X n) where
  /-- the objects `Yₙ` of the system -/
  obj : ℕ → D
  /-- the morphisms `Yₙ ⟶ Xₙ` to the terms of the complex -/
  π : ∀ n, obj n ⟶ X n
  /-- the morphism `Y₀ ⟶ X₀` is an isomorphism -/
  isIso_π_zero : IsIso (π 0) := by infer_instance
  /-- the morphisms `Xₙ₊₁ ⟶ Yₙ` -/
  p : ∀ n, X (n + 1) ⟶ obj n
  /-- the connecting morphisms `Yₙ ⟶ Yₙ₊₁⟦1⟧` -/
  δ : ∀ n, obj n ⟶ (obj (n + 1))⟦(1 : ℤ)⟧
  /-- the triangles `Yₙ₊₁ ⟶ Xₙ₊₁ ⟶ Yₙ ⟶ Yₙ₊₁⟦1⟧` are distinguished -/
  distinguished : ∀ n, Triangle.mk (π (n + 1)) (p n) (δ n) ∈ distTriang D
  /-- the composition `Xₙ₊₁ ⟶ Yₙ ⟶ Xₙ` is the morphism `d n` of the complex -/
  p_comp_π : ∀ n, p n ≫ π n = d n

attribute [instance] SequentialPostnikovSystem.isIso_π_zero

omit [HasZeroObject D] [∀ t : ℤ, (shiftFunctor D t).Additive] [Pretriangulated D] in
/-- If all morphisms `A⟦t⟧ ⟶ B` are zero for the natural numbers `t > 0`, then they are for the
integers `t > 0`. -/
private theorem hom_shift_int_eq_zero_of_nat {A B : D}
    (h : ∀ t : ℕ, 0 < t → ∀ f : A⟦(t : ℤ)⟧ ⟶ B, f = 0)
    (t : ℤ) (ht : 0 < t) (f : A⟦t⟧ ⟶ B) : f = 0 := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt ht)
  exact h n (by lia) f

/-- The Postnikov system of a truncation without its last object. -/
private def truncatePostnikovSystem {X : ℕ → D} {d : ∀ n, X (n + 1) ⟶ X n} {n : ℕ}
    (P : PostnikovSystem (fun i : Fin (n + 2) ↦ X i.val) (fun i : Fin (n + 1) ↦ d i.val)) :
    PostnikovSystem (fun i : Fin (n + 1) ↦ X i.val) (fun i : Fin n ↦ d i.val) where
  obj i := P.obj i.castSucc
  π i := P.π i.castSucc
  isIso_π_zero := P.isIso_π_zero
  p i := P.p i.castSucc
  δ i := P.δ i.castSucc
  distinguished i := P.distinguished i.castSucc
  p_comp_π i := P.p_comp_π i.castSucc

/-- Let `⋯ ⟶ X₂ ⟶ X₁ ⟶ X₀` be a complex such that all morphisms `Xᵢ⟦t⟧ ⟶ Xⱼ` with `t > 0` are zero.
Then it has a sequential Postnikov system. -/
theorem nonempty_sequentialPostnikovSystem (X : ℕ → D) (d : ∀ n, X (n + 1) ⟶ X n)
    (hd : ∀ n, d (n + 1) ≫ d n = 0)
    (h : ∀ i j t : ℕ, 0 < t → ∀ f : (X i)⟦(t : ℤ)⟧ ⟶ X j, f = 0) :
    Nonempty (SequentialPostnikovSystem X d) := by
  have hP (n : ℕ) : Nonempty (PostnikovSystem
      (fun i : Fin (n + 1) ↦ X i.val) (fun i : Fin n ↦ d i.val)) :=
    nonempty_postnikovSystem_of_hom_shift_eq_zero _ _ (fun i _ ↦ hd i.val)
      fun i j _ f ↦ hom_shift_int_eq_zero_of_nat (h i.val j.val) _ (by lia) f
  let P n := Classical.choice (hP n)
  have he (n : ℕ) : ∃ e : ∀ i, (P n).obj i ≅ (P (n + 1)).obj i.castSucc,
      ∀ i, (e i).hom ≫ (P (n + 1)).π i.castSucc = (P n).π i := by
    obtain ⟨e, he, _, _⟩ := PostnikovSystem.exists_iso
      (fun i j hij f ↦ hom_shift_int_eq_zero_of_nat (h i.val j.val) _ (by lia) f)
      (P n) (truncatePostnikovSystem (P (n + 1)))
      (fun _ ↦ Iso.refl _) (fun _ ↦ by simp)
    exact ⟨e, fun i ↦ by
      simpa only [truncatePostnikovSystem, Category.comp_id, Iso.refl_hom] using he i⟩
  choose e he using he
  refine ⟨{
    obj := fun n ↦ (P n).obj (Fin.last n)
    π := fun n ↦ (P n).π (Fin.last n)
    isIso_π_zero := (P 0).isIso_π_zero
    p := fun n ↦ (P (n + 1)).p (Fin.last n) ≫ (e n (Fin.last n)).inv
    δ := fun n ↦ (e n (Fin.last n)).hom ≫ (P (n + 1)).δ (Fin.last n)
    distinguished := ?_
    p_comp_π := ?_ }⟩
  · intro n
    refine isomorphic_distinguished _ ((P (n + 1)).distinguished (Fin.last n)) _ ?_
    exact Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (e n (Fin.last n))
      (by simp) (by simp) (by simp)
  · intro n
    rw [← he n (Fin.last n)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact (P (n + 1)).p_comp_π (Fin.last n)

/-- The morphism `Yₙ⟦n⟧ ⟶ Yₙ₊₁⟦n + 1⟧` given by the connecting morphism. -/
noncomputable def SequentialPostnikovSystem.sequenceStep {X : ℕ → D}
    {d : ∀ n, X (n + 1) ⟶ X n} (P : SequentialPostnikovSystem X d) (n : ℕ) :
    (P.obj n)⟦(n : ℤ)⟧ ⟶ (P.obj (n + 1))⟦((n + 1 : ℕ) : ℤ)⟧ :=
  (P.δ n)⟦(n : ℤ)⟧' ≫
    ((shiftFunctorAdd' D 1 (n : ℤ) ((n + 1 : ℕ) : ℤ) (by lia)).app (P.obj (n + 1))).inv

/-- The sequence `n ↦ Yₙ⟦n⟧`. Its homotopy colimit is the totalization of the complex. -/
noncomputable def SequentialPostnikovSystem.sequence {X : ℕ → D} {d : ∀ n, X (n + 1) ⟶ X n}
    (P : SequentialPostnikovSystem X d) : ℕ ⥤ D :=
  Functor.ofSequence P.sequenceStep

/-- The objects of the sequence `n ↦ Yₙ⟦n⟧`. -/
@[simp] theorem SequentialPostnikovSystem.sequence_obj {X : ℕ → D}
    {d : ∀ n, X (n + 1) ⟶ X n} (P : SequentialPostnikovSystem X d) (n : ℕ) :
    P.sequence.obj n = (P.obj n)⟦(n : ℤ)⟧ :=
  rfl

/-- The transition morphisms of the sequence `n ↦ Yₙ⟦n⟧`. -/
@[simp] theorem SequentialPostnikovSystem.sequence_map_succ {X : ℕ → D}
    {d : ∀ n, X (n + 1) ⟶ X n} (P : SequentialPostnikovSystem X d) (n : ℕ) :
    P.sequence.map (homOfLE (Nat.le_succ n)) = P.sequenceStep n :=
  Functor.ofSequence_map_homOfLE_succ P.sequenceStep n

section Comparison

/-- The Postnikov system of the truncation of length `n` given by a sequential one. -/
def SequentialPostnikovSystem.truncate {X : ℕ → D} {d : ∀ n, X (n + 1) ⟶ X n}
    (P : SequentialPostnikovSystem X d) (n : ℕ) :
    PostnikovSystem (fun i : Fin (n + 1) ↦ X i.val) (fun i : Fin n ↦ d i.val) where
  obj i := P.obj i.val
  π i := P.π i.val
  isIso_π_zero := P.isIso_π_zero
  p i := P.p i.val
  δ i := P.δ i.val
  distinguished i := P.distinguished i.val
  p_comp_π i := P.p_comp_π i.val

end Comparison

end Defs

/-! ### The image of a sequential Postnikov system under a triangulated functor -/

section Map

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ t : ℤ, (shiftFunctor C t).Additive] [Pretriangulated C]
variable {D : Type u'} [Category.{v'} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ t : ℤ, (shiftFunctor D t).Additive] [Pretriangulated D]

/-- The image of a sequential Postnikov system under an exact functor. -/
def SequentialPostnikovSystem.map {X : ℕ → C} {d : ∀ n, X (n + 1) ⟶ X n}
    (P : SequentialPostnikovSystem X d) (F : C ⥤ D) [F.Additive] [F.CommShift ℤ]
    [F.IsTriangulated] :
    SequentialPostnikovSystem (fun n ↦ F.obj (X n)) (fun n ↦ F.map (d n)) where
  obj n := F.obj (P.obj n)
  π n := F.map (P.π n)
  isIso_π_zero := inferInstanceAs (IsIso (F.map (P.π 0)))
  p n := F.map (P.p n)
  δ n := F.map (P.δ n) ≫ (F.commShiftIso (1 : ℤ)).hom.app (P.obj (n + 1))
  distinguished n := F.map_distinguished _ (P.distinguished n)
  p_comp_π n := by rw [← F.map_comp, P.p_comp_π]

/-- An exact functor is compatible with the morphisms `Yₙ⟦n⟧ ⟶ Yₙ₊₁⟦n + 1⟧`. -/
private theorem map_sequenceStep {X : ℕ → C} {d : ∀ n, X (n + 1) ⟶ X n}
    (P : SequentialPostnikovSystem X d) (F : C ⥤ D) [F.Additive] [F.CommShift ℤ]
    [F.IsTriangulated] (n : ℕ) :
    F.map (P.sequenceStep n) ≫ (F.commShiftIso ((n + 1 : ℕ) : ℤ)).hom.app (P.obj (n + 1)) =
      (F.commShiftIso (n : ℤ)).hom.app (P.obj n) ≫ (P.map F).sequenceStep n := by
  have hnat := (F.commShiftIso (n : ℤ)).hom.naturality (P.δ n)
  simp only [Functor.comp_map] at hnat
  simp only [SequentialPostnikovSystem.sequenceStep, SequentialPostnikovSystem.map,
    Iso.app_inv, Functor.map_comp, Category.assoc]
  rw [F.commShiftIso_add' (show (1 : ℤ) + (n : ℤ) = ((n + 1 : ℕ) : ℤ) by lia)]
  simp only [Functor.CommShift.isoAdd'_hom_app, Functor.comp_obj, ← F.map_comp_assoc,
    Iso.inv_hom_id_app]
  rw [Category.comp_id, reassoc_of% hnat]

/-- The image under an exact functor of the sequence `n ↦ Yₙ⟦n⟧` is the sequence of the image. -/
noncomputable def SequentialPostnikovSystem.sequenceMapIso {X : ℕ → C}
    {d : ∀ n, X (n + 1) ⟶ X n}
    (P : SequentialPostnikovSystem X d) (F : C ⥤ D) [F.Additive] [F.CommShift ℤ]
    [F.IsTriangulated] :
    P.sequence ⋙ F ≅ (P.map F).sequence :=
  NatIso.ofComponents (fun n ↦ (F.commShiftIso (n : ℤ)).app (P.obj n))
    (fun {_ _} f ↦ (NatTrans.ofSequence
      (F := P.sequence ⋙ F) (G := (P.map F).sequence)
      (fun n ↦ (F.commShiftIso (n : ℤ)).hom.app (P.obj n))
      (fun n ↦ by
        rw [Functor.comp_map, SequentialPostnikovSystem.sequence_map_succ,
          SequentialPostnikovSystem.sequence_map_succ]
        exact map_sequenceStep P F n)).naturality f)

/-- The components of `SequentialPostnikovSystem.sequenceMapIso` are the isomorphisms of the functor
with the shift. -/
@[simp] theorem SequentialPostnikovSystem.sequenceMapIso_hom_app {X : ℕ → C}
    {d : ∀ n, X (n + 1) ⟶ X n} (P : SequentialPostnikovSystem X d) (F : C ⥤ D) [F.Additive]
    [F.CommShift ℤ] [F.IsTriangulated] (n : ℕ) :
    (P.sequenceMapIso F).hom.app n = (F.commShiftIso (n : ℤ)).hom.app (P.obj n) :=
  rfl

end Map

end CategoryTheory.Triangulated

end
