/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/RingTheory/Finiteness/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Finiteness.Basic
import Preliminaries.Tags.StacksAttribute

/-!
# Finite modules and isomorphisms of rings
-/

@[expose] public section

add_to_stacks 0560 Module.Finite.of_restrictScalars_finite
add_to_stacks 00GL RingHom.Finite.comp

/-- Let `e₁ : A₁ ≃+* A₂` and `e₂ : B₁ ≃+* B₂` commute with the algebra structures. If `B₁` is finite
over `A₁`, then `B₂` is finite over `A₂`. Mathlib's `Module.Finite.of_equiv_equiv` is the case of
commutative `B₁` and `B₂`. -/
theorem Module.Finite.of_equiv_equiv' {A₁ B₁ A₂ B₂ : Type*}
    [CommSemiring A₁] [Semiring B₁] [CommSemiring A₂] [Semiring B₂]
    [Algebra A₁ B₁] [Algebra A₂ B₂] (e₁ : A₁ ≃+* A₂) (e₂ : B₁ ≃+* B₂)
    (he : (algebraMap A₂ B₂).comp e₁ = .comp e₂ (algebraMap A₁ B₁))
    [Module.Finite A₁ B₁] : Module.Finite A₂ B₂ := by
  algebraize [e₁.toRingHom]
  let : Algebra A₁ B₂ := .compHom B₂ (algebraMap A₁ A₂)
  have : IsScalarTower A₁ A₂ B₂ := .of_algebraMap_eq fun x ↦ rfl
  have h (a₁) : algebraMap A₂ B₂ (e₁ a₁) = algebraMap A₁ B₂ a₁ := rfl
  let e₂' : B₁ ≃ₗ[A₁] B₂ :=
  { __ := e₂
    map_smul' a₁ b₁ := by simpa [Algebra.smul_def, h] using congr($he.symm a₁ * _) }
  have : Module.Finite A₁ B₂ := .equiv e₂'
  exact .of_restrictScalars_finite A₁ A₂ B₂

/-- Let `e₁ : A₁ ≃+* A₂` and `e₂ : B₁ ≃+* B₂` commute with the algebra structures. Then `B₁` is
finite over `A₁` if and only if `B₂` is finite over `A₂`. -/
theorem Module.finite_iff_of_equiv_equiv {A₁ B₁ A₂ B₂ : Type*}
    [CommSemiring A₁] [Semiring B₁] [CommSemiring A₂] [Semiring B₂]
    [Algebra A₁ B₁] [Algebra A₂ B₂] (e₁ : A₁ ≃+* A₂) (e₂ : B₁ ≃+* B₂)
    (he : (algebraMap A₂ B₂).comp e₁ = .comp e₂ (algebraMap A₁ B₁)) :
    Module.Finite A₁ B₁ ↔ Module.Finite A₂ B₂ :=
  have he' (x) : algebraMap A₂ B₂ (e₁ x) = e₂ (algebraMap A₁ B₁ x) := congr($he x)
  ⟨fun _ ↦ .of_equiv_equiv' e₁ e₂ he, fun _ ↦ .of_equiv_equiv' e₁.symm e₂.symm <| by
    simp [RingHom.ext_iff, e₁.surjective.forall, he']⟩
