/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Preadditive/RetractsOfFiniteFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat

/-!
# Retracts of finite free objects

An object of a preadditive category with finite biproducts is a *retract of a finite free object* on
`O` if it is a retract of a finite biproduct of copies of `O`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v v' w u u'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] (O : C)

/-! ### Retracts of finite free objects -/

/-- An object is a *retract of a finite free object* when it is a retract of `O^{⊕n}`, the
biproduct of `n` copies of `O`, for some `n`. -/
def IsRetractOfFiniteFree [HasFiniteBiproducts C] (O M : C) : Prop :=
  ∃ (n : ℕ) (i : M ⟶ ⨁ fun _ : Fin n ↦ O) (p : (⨁ fun _ : Fin n ↦ O) ⟶ M), i ≫ p = 𝟙 M

variable {O} in
/-- Being a retract of a finite free object is invariant under isomorphism. -/
lemma IsRetractOfFiniteFree.of_iso [HasFiniteBiproducts C] {M N : C}
    (h : IsRetractOfFiniteFree O M) (e : M ≅ N) : IsRetractOfFiniteFree O N := by
  obtain ⟨n, i, p, hip⟩ := h
  exact ⟨n, e.inv ≫ i, p ≫ e.hom, by simp [reassoc_of% hip]⟩

/-- `O` itself is a retract of a finite free object. -/
lemma isRetractOfFiniteFree_self [HasFiniteBiproducts C] : IsRetractOfFiniteFree O O :=
  ⟨1, biproduct.ι (fun _ : Fin 1 ↦ O) 0, biproduct.π _ 0, biproduct.ι_π_self _ _⟩

/-! ### Images under additive functors -/

variable {O} {D : Type u'} [Category.{v'} D] [Preadditive D] {O' : D} (F : C ⥤ D) [F.Additive]
  [HasFiniteBiproducts C]

/-- `F` carries retracts of finite free objects to retracts of finite free objects. -/
lemma IsRetractOfFiniteFree.map [HasFiniteBiproducts D] (e : F.obj O ≅ O') {M : C}
    (hM : IsRetractOfFiniteFree O M) : IsRetractOfFiniteFree O' (F.obj M) := by
  obtain ⟨n, i, p, hip⟩ := hM
  let b : F.obj (⨁ fun _ : Fin n ↦ O) ≅ ⨁ fun _ : Fin n ↦ O' :=
    F.mapBiproduct _ ≪≫ biproduct.mapIso fun _ ↦ e
  exact ⟨n, F.map i ≫ b.hom, b.inv ≫ F.map p, by simp [← F.map_comp, hip]⟩

end CategoryTheory
