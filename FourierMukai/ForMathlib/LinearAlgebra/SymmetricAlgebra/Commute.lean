/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForMathlib.Algebra.DirectSum.HomogeneousEnd
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# Modules over a symmetric algebra from commuting operators

A linear map `f : E →ₗ[R] A` into an algebra that need not be commutative, with pairwise
commuting values, extends to an algebra homomorphism from the symmetric algebra of `E`.  In
particular a linear family of pairwise commuting endomorphisms of an `R`-module `V`, indexed by
`E`, makes `V` a module over `SymmetricAlgebra R E`; when `V` is graded and the endomorphisms
raise degrees by `d` (`DirectSum.homogeneousEnd`), the generators act homogeneously of degree `d`.

## Main definitions

* `SymmetricAlgebra.liftOfCommute`: the algebra homomorphism `SymmetricAlgebra R E →ₐ[R] A`.
* `SymmetricAlgebra.moduleOfCommute`: the module structure over `SymmetricAlgebra R E`.

## Main results

* `SymmetricAlgebra.eq_liftOfCommute`: `liftOfCommute f hf` is the only algebra homomorphism
  sending `ι x` to `f x`.
* `SymmetricAlgebra.moduleOfCommute_ι_smul`: the generator `ι x` acts by `T x`.
* `SymmetricAlgebra.moduleOfCommute_ι_smul_of`: on a graded module, for operators with
  components `χ x n : V n →ₗ[R] V (n + d)`, the generator `ι x` sends the element `v` of degree
  `n` to `χ x n v` of degree `n + d`.

## Tags

symmetric algebra, commuting endomorphisms, graded module
-/

open scoped IsMulCommutative

namespace SymmetricAlgebra

variable {R : Type*} [CommSemiring R] {E : Type*} [AddCommMonoid E] [Module R E] {A : Type*}
  [Semiring A] [Algebra R A]

/-- The algebra homomorphism from the symmetric algebra of `E` that extends a linear map
`f : E →ₗ[R] A` with pairwise commuting values in an algebra that need not be commutative. -/
def liftOfCommute (f : E →ₗ[R] A) (hf : ∀ x y, Commute (f x) (f y)) :
    SymmetricAlgebra R E →ₐ[R] A :=
  haveI : IsMulCommutative (Algebra.adjoin R (Set.range f)) :=
    Algebra.isMulCommutative_adjoin R <| by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ -
      exact hf x y
  (Algebra.adjoin R (Set.range f)).val.comp
    (lift
      { toFun := fun x ↦ (⟨f x, Algebra.subset_adjoin ⟨x, rfl⟩⟩ : Algebra.adjoin R (Set.range f))
        map_add' := fun x y ↦ Subtype.ext (map_add f x y)
        map_smul' := fun r x ↦ Subtype.ext (map_smul f r x) })

@[simp]
theorem liftOfCommute_ι (f : E →ₗ[R] A) (hf : ∀ x y, Commute (f x) (f y)) (x : E) :
    liftOfCommute f hf (ι R E x) = f x := by
  simp [liftOfCommute]

@[simp]
theorem liftOfCommute_comp_ι (f : E →ₗ[R] A) (hf : ∀ x y, Commute (f x) (f y)) :
    (liftOfCommute f hf).toLinearMap ∘ₗ ι R E = f :=
  LinearMap.ext <| liftOfCommute_ι f hf

/-- Algebra homomorphisms from the symmetric algebra, into an algebra that need not be
commutative, are equal when they agree on the generators. -/
theorem algHom_ext' {F G : SymmetricAlgebra R E →ₐ[R] A}
    (h : F.toLinearMap ∘ₗ ι R E = G.toLinearMap ∘ₗ ι R E) : F = G := by
  refine AlgHom.ext fun a ↦ ?_
  induction a using SymmetricAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes]
  | ι x => exact LinearMap.congr_fun h x
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- An algebra homomorphism from the symmetric algebra is determined by the images of the
generators: `liftOfCommute f hf` is the only one sending `ι x` to `f x`. -/
theorem eq_liftOfCommute (f : E →ₗ[R] A) (hf : ∀ x y, Commute (f x) (f y))
    (φ : SymmetricAlgebra R E →ₐ[R] A) (hφ : ∀ x, φ (ι R E x) = f x) : φ = liftOfCommute f hf :=
  algHom_ext' <| LinearMap.ext fun x ↦ (hφ x).trans (liftOfCommute_ι f hf x).symm

/-- In a commutative algebra, `liftOfCommute` is `lift`. -/
theorem liftOfCommute_eq_lift {B : Type*} [CommSemiring B] [Algebra R B] (f : E →ₗ[R] B) :
    liftOfCommute f (fun x y ↦ Commute.all (f x) (f y)) = lift f :=
  (eq_liftOfCommute f _ (lift f) (lift_ι_apply f)).symm

variable {V : Type*} [AddCommMonoid V] [Module R V]

/-- The module structure over `SymmetricAlgebra R E` on an `R`-module `V` with a linear family
`T : E →ₗ[R] Module.End R V` of pairwise commuting endomorphisms: `ι x` acts by `T x`.
Reducible, as `Module.compHom`: it is a non-instance used as a local instance. -/
abbrev moduleOfCommute (T : E →ₗ[R] Module.End R V)
    (hT : ∀ x y, Commute (T x) (T y)) : Module (SymmetricAlgebra R E) V :=
  Module.compHom V (liftOfCommute T hT).toRingHom

theorem moduleOfCommute_smul_def (T : E →ₗ[R] Module.End R V) (hT : ∀ x y, Commute (T x) (T y))
    (a : SymmetricAlgebra R E) (v : V) :
    letI := moduleOfCommute T hT
    a • v = liftOfCommute T hT a v :=
  rfl

/-- For the module structure `moduleOfCommute T hT`, the generator `ι x` of the symmetric algebra
acts by the endomorphism `T x`. -/
theorem moduleOfCommute_ι_smul (T : E →ₗ[R] Module.End R V) (hT : ∀ x y, Commute (T x) (T y))
    (x : E) (v : V) :
    letI := moduleOfCommute T hT
    ι R E x • v = T x v := by
  rw [moduleOfCommute_smul_def, liftOfCommute_ι]

theorem moduleOfCommute_algebraMap_smul (T : E →ₗ[R] Module.End R V)
    (hT : ∀ x y, Commute (T x) (T y)) (r : R) (v : V) :
    letI := moduleOfCommute T hT
    algebraMap R (SymmetricAlgebra R E) r • v = r • v := by
  rw [moduleOfCommute_smul_def, AlgHom.commutes, Module.algebraMap_end_apply]

/-- The action of the symmetric algebra extends that of the coefficients. -/
theorem isScalarTower_moduleOfCommute (T : E →ₗ[R] Module.End R V)
    (hT : ∀ x y, Commute (T x) (T y)) :
    letI := moduleOfCommute T hT
    IsScalarTower R (SymmetricAlgebra R E) V :=
  letI := moduleOfCommute T hT
  .of_algebraMap_smul (moduleOfCommute_algebraMap_smul T hT)

variable {κ : Type*} [DecidableEq κ] [Add κ] {W : κ → Type*} [∀ n, AddCommMonoid (W n)]
  [∀ n, Module R (W n)]

open DirectSum in
/-- On a graded module, for a linear family of pairwise commuting operators with components
`χ x n : W n →ₗ[R] W (n + d)`, the generator `ι x` of the symmetric algebra sends an element `v`
of degree `n` to `χ x n v`, of degree `n + d`. -/
theorem moduleOfCommute_ι_smul_of (d : κ) (T : E →ₗ[R] Module.End R (⨁ n, W n))
    (hT : ∀ x y, Commute (T x) (T y)) (χ : E → ∀ n, W n →ₗ[R] W (n + d))
    (hχ : ∀ x, T x = homogeneousEnd d (χ x)) (x : E) (n : κ) (v : W n) :
    letI := moduleOfCommute T hT
    ι R E x • of W n v = of W (n + d) (χ x n v) := by
  rw [moduleOfCommute_ι_smul, hχ, homogeneousEnd_of]

end SymmetricAlgebra
