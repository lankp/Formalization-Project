/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Modules that are vector spaces over a residue field

Let `p` be a prime ideal of a commutative ring `R`.  An `R`-module annihilated by `p` on which every
element outside `p` acts bijectively is a direct sum of copies of the residue field at `p`.

## Main results

* `Ideal.ResidueField.exists_linearEquiv_finsupp`

## Tags

residue field, vector space
-/

public section

universe u v

open TensorProduct nonZeroDivisors

/-- An `R`-module annihilated by the prime ideal `p` on which every element outside `p` acts
bijectively is a direct sum of copies of the residue field at `p`. -/
theorem Ideal.ResidueField.exists_linearEquiv_finsupp {R : Type u} [CommRing R] (p : Ideal R)
    [p.IsPrime] (V : Type v) [AddCommGroup V] [Module R V] (hp : ∀ a ∈ p, ∀ x : V, a • x = 0)
    (hs : ∀ s ∉ p, Function.Bijective fun x : V ↦ s • x) :
    ∃ ι : Type (max u v), Nonempty (V ≃ₗ[R] ι →₀ p.ResidueField) := by
  have hV : Module.IsTorsionBySet R V (p : Set R) := fun x a ↦ hp a.1 a.2 x
  let : Module (R ⧸ p) V := hV.module
  have : IsScalarTower R (R ⧸ p) V := hV.isScalarTower
  have hloc : IsLocalizedModule (R ⧸ p)⁰ (LinearMap.id : V →ₗ[R ⧸ p] V) :=
    { map_units := fun ⟨s, hs0⟩ ↦ (Module.End.isUnit_iff _).2 <| by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
        exact hs s fun h ↦ nonZeroDivisors.ne_zero hs0 (Ideal.Quotient.eq_zero_iff_mem.2 h)
      surj := fun y ↦ ⟨(y, 1), one_smul _ y⟩
      exists_of_eq := fun h ↦ ⟨1, congrArg _ h⟩ }
  have : IsScalarTower R (R ⧸ p) p.ResidueField := inferInstance
  let b := Module.Basis.ofVectorSpace p.ResidueField (p.ResidueField ⊗[R ⧸ p] V)
  let e : V ≃ₗ[R ⧸ p] p.ResidueField ⊗[R ⧸ p] V := IsLocalizedModule.linearEquiv (R ⧸ p)⁰
    (LinearMap.id : V →ₗ[R ⧸ p] V) (TensorProduct.mk (R ⧸ p) p.ResidueField V 1)
  exact ⟨_, ⟨(e.restrictScalars R).trans
    ((b.repr.restrictScalars (R ⧸ p)).restrictScalars R)⟩⟩
