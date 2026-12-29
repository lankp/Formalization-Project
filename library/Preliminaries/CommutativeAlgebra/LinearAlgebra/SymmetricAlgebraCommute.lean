/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.GradedMulAction
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Preliminaries.CommutativeAlgebra.DirectSum.HomogeneousEnd
public import Preliminaries.CommutativeAlgebra.MvPolynomial.Commute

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
* `SymmetricAlgebra.homogeneousSubmodule`: the elements of a given degree, for the grading of the
  symmetric algebra in which the generators have degree `d`.

## Main results

* `SymmetricAlgebra.gradedSMul_moduleOfCommute`: for operators of degree `d`, an element of degree
  `e` of the symmetric algebra raises degrees by `e`.
* `SymmetricAlgebra.eq_liftOfCommute`: `liftOfCommute f hf` is the only algebra homomorphism
  sending `ι x` to `f x`.
* `SymmetricAlgebra.eq_moduleOfCommute`: `moduleOfCommute T hT` is the only module structure
  extending that of the coefficients for which `ι x` acts by `T x`.
* `SymmetricAlgebra.moduleOfCommute_ι_smul`: the generator `ι x` acts by `T x`.
* `SymmetricAlgebra.moduleOfCommute_ι_smul_of`: on a graded module, for operators with
  components `χ x n : V n →ₗ[R] V (n + d)`, the generator `ι x` sends the element `v` of degree
  `n` to `χ x n v` of degree `n + d`.

## Tags

symmetric algebra, commuting endomorphisms, graded module
-/

@[expose] public section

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

/-- The algebra homomorphism from the symmetric algebra of `E` that extends a linear map `f` with
pairwise commuting values has the value `f x` at the element `x` of `E`. -/
@[simp]
theorem liftOfCommute_ι (f : E →ₗ[R] A) (hf : ∀ x y, Commute (f x) (f y)) (x : E) :
    liftOfCommute f hf (ι R E x) = f x := by
  simp [liftOfCommute]

/-- The algebra homomorphism from the symmetric algebra of `E` that extends a linear map `f` with
pairwise commuting values restricts to `f` on `E`. -/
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

/-- For the module structure over the symmetric algebra of `E` given by a linear family `T` of
pairwise commuting endomorphisms of `V`, an element `a` acts by its image under the algebra
homomorphism to `End(V)` that extends `T`. -/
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

/-- For the module structure over the symmetric algebra of `E` given by a linear family of pairwise
commuting endomorphisms of the `R`-module `V`, the scalars from `R` act by the multiplication of the
`R`-module `V`. -/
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

/-- Let $T$ be a linear family of commuting endomorphisms of $V$, indexed by $E$, and $v_i \in E$.
If $V$ is a finite module over the polynomial ring whose variables act by the $T(v_i)$, then it is a
finite module over the symmetric algebra of $E$: the action of the polynomial ring factors through
the homomorphism $R[t_i] \to \operatorname{Sym}_R(E)$ with $t_i \mapsto v_i$. -/
theorem finite_moduleOfCommute_of_mvPolynomial {ι' : Type*} (T : E →ₗ[R] Module.End R V)
    (hT : ∀ x y, Commute (T x) (T y)) (v : ι' → E)
    (h : letI := MvPolynomial.moduleOfCommute (fun i ↦ T (v i)) (fun i j ↦ hT (v i) (v j))
      Module.Finite (MvPolynomial ι' R) V) :
    letI := moduleOfCommute T hT
    Module.Finite (SymmetricAlgebra R E) V := by
  let := MvPolynomial.moduleOfCommute (fun i ↦ T (v i)) (fun i j ↦ hT (v i) (v j))
  let := moduleOfCommute T hT
  let φ : MvPolynomial ι' R →ₐ[R] SymmetricAlgebra R E := MvPolynomial.aeval fun i ↦ ι R E (v i)
  have hφ (p : MvPolynomial ι' R) (x : V) : φ p • x = p • x :=
    congrArg (fun ψ : MvPolynomial ι' R →ₐ[R] Module.End R V ↦ ψ p x)
      (MvPolynomial.eq_aevalOfCommute (fun i ↦ T (v i)) (fun i j ↦ hT (v i) (v j))
        ((liftOfCommute T hT).comp φ) fun i ↦ by simp [φ])
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower (MvPolynomial ι' R) (SymmetricAlgebra R E) V :=
    .of_algebraMap_smul hφ
  exact Module.Finite.of_restrictScalars_finite (MvPolynomial ι' R) (SymmetricAlgebra R E) V

/-- The module structure `moduleOfCommute T hT` is the only one over the symmetric algebra which
extends the action of the coefficients and for which `ι x` acts by `T x`. -/
theorem eq_moduleOfCommute (T : E →ₗ[R] Module.End R V) (hT : ∀ x y, Commute (T x) (T y))
    (m : Module (SymmetricAlgebra R E) V) [IsScalarTower R (SymmetricAlgebra R E) V]
    (h : ∀ x v, ι R E x • v = T x v) : m = moduleOfCommute T hT :=
  Module.ext' _ _ fun a v ↦ LinearMap.congr_fun (DFunLike.congr_fun
    (eq_liftOfCommute T hT (Algebra.lsmul R R V) fun x ↦ LinearMap.ext (h x)) a) v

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

variable (R E) in
/-- The elements of degree `e` of the symmetric algebra of `E`, when `E` is placed in degree `d`:
the sums of products of `m` elements of `E`, for the `m` with `m d = e`. -/
def homogeneousSubmodule (d e : ℤ) : Submodule R (SymmetricAlgebra R E) :=
  ⨆ (m : ℕ) (_ : m * d = e), LinearMap.range (ι R E) ^ m

/-- When `E` is placed in degree `d`, the products of `m` elements of `E` in the symmetric algebra
have degree `m d`. -/
lemma pow_range_ι_le_homogeneousSubmodule (d : ℤ) (m : ℕ) :
    LinearMap.range (ι R E) ^ m ≤ homogeneousSubmodule R E d (m * d) :=
  le_iSup₂_of_le m rfl le_rfl

/-- When `E` is placed in degree `d`, its elements have degree `d` in the symmetric algebra. -/
lemma ι_mem_homogeneousSubmodule (d : ℤ) (x : E) : ι R E x ∈ homogeneousSubmodule R E d d := by
  have h : ι R E x ∈ LinearMap.range (ι R E) ^ 1 := by
    rw [pow_one]
    exact ⟨x, rfl⟩
  have h' := pow_range_ι_le_homogeneousSubmodule d 1 h
  rwa [Nat.cast_one, one_mul] at h'

open DirectSum in
/-- For a linear family of pairwise commuting operators of degree `d` on a graded module, an element
of degree `e` of the symmetric algebra, whose generators have degree `d`, sends elements of degree
`n` to elements of degree `e + n`. -/
theorem gradedSMul_moduleOfCommute {W : ℤ → Type*} [∀ n, AddCommMonoid (W n)]
    [∀ n, Module R (W n)] {d : ℤ} (T : E →ₗ[R] Module.End R (⨁ n, W n))
    (hT : ∀ x y, Commute (T x) (T y))
    (hd : ∀ x n (v : W n), ∃ w : W (n + d), T x (of W n v) = of W (n + d) w) :
    letI := moduleOfCommute T hT
    SetLike.GradedSMul (homogeneousSubmodule R E d) fun n ↦ LinearMap.range (lof R ℤ W n) := by
  let := moduleOfCommute T hT
  have := isScalarTower_moduleOfCommute T hT
  refine ⟨fun e n a v ha hv ↦ ?_⟩
  let N : Submodule R (SymmetricAlgebra R E) :=
    (LinearMap.range (lof R ℤ W (e + n))).comap ((LinearMap.toSpanSingleton
      (SymmetricAlgebra R E) (⨁ n, W n) v).restrictScalars R)
  suffices h : homogeneousSubmodule R E d e ≤ N from h ha
  refine iSup₂_le fun m hm ↦ ?_
  clear ha
  subst hm
  intro a ha
  change a • v ∈ LinearMap.range (lof R ℤ W (m * d + n))
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [moduleOfCommute_algebraMap_smul, Nat.cast_zero, zero_mul, zero_add]
    exact Submodule.smul_mem _ r hv
  | add a b i _ _ ha hb =>
    rw [add_smul]
    exact Submodule.add_mem _ ha hb
  | mem_mul b hb i a _ ha =>
    obtain ⟨x, rfl⟩ := hb
    obtain ⟨w, hw⟩ := ha
    obtain ⟨w', hw'⟩ := hd x _ w
    rw [mul_smul, moduleOfCommute_ι_smul, ← hw, lof_eq_of, hw',
      show ((i.succ : ℕ) : ℤ) * d + n = i * d + n + d by push_cast; ring]
    exact ⟨w', rfl⟩

end SymmetricAlgebra
