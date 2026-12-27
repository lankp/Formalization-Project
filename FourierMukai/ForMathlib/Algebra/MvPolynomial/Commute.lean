/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Evaluation of multivariate polynomials at commuting elements

A family of pairwise commuting elements of an algebra `A` over a commutative semiring `R`, not
assumed commutative, defines an algebra homomorphism from the polynomial ring; in particular a
family of pairwise commuting endomorphisms of an `R`-module `V` makes `V` a module over the
polynomial ring.

## Main definitions

* `MvPolynomial.aevalOfCommute`: the algebra homomorphism `MvPolynomial ι R →ₐ[R] A` sending
  `X i` to `f i`, for a pairwise commuting family `f`.
* `MvPolynomial.moduleOfCommute`: the module structure over `MvPolynomial ι R` on an `R`-module
  with a pairwise commuting family of endomorphisms.
* `MvPolynomial.submoduleOfCommute`: a submodule stable under the endomorphisms, as a submodule
  over the polynomial ring.

## Tags

polynomial ring, commuting endomorphisms
-/

@[expose] public section

open scoped IsMulCommutative

namespace MvPolynomial

variable {R : Type*} {ι : Type*} [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A]

/-- The algebra homomorphism from the polynomial ring that sends `X i` to `f i`, for a pairwise
commuting family `f` of elements of an algebra that need not be commutative. -/
noncomputable def aevalOfCommute (f : ι → A) (hf : ∀ i j, Commute (f i) (f j)) :
    MvPolynomial ι R →ₐ[R] A :=
  haveI : IsMulCommutative (Algebra.adjoin R (Set.range f)) :=
    Algebra.isMulCommutative_adjoin R <| by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -
      exact hf i j
  (Algebra.adjoin R (Set.range f)).val.comp
    (aeval fun i ↦ (⟨f i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin R (Set.range f)))

/-- The algebra homomorphism from the polynomial ring given by a pairwise commuting family `f` of
elements sends the variable `X i` to `f i`. -/
@[simp]
theorem aevalOfCommute_X (f : ι → A) (hf : ∀ i j, Commute (f i) (f j)) (i : ι) :
    aevalOfCommute (R := R) f hf (X i) = f i := by
  simp [aevalOfCommute]

/-- The algebra homomorphism from the polynomial ring over `R` to an `R`-algebra `A` given by a
pairwise commuting family of elements sends the constant `r` to the image of `r` in `A`. -/
theorem aevalOfCommute_C (f : ι → A) (hf : ∀ i j, Commute (f i) (f j)) (r : R) :
    aevalOfCommute f hf (C r) = algebraMap R A r := by
  simp [aevalOfCommute]

/-- An algebra homomorphism from the polynomial ring is determined by the images of the
variables: `aevalOfCommute f hf` is the only one sending `X i` to `f i`. -/
theorem eq_aevalOfCommute (f : ι → A) (hf : ∀ i j, Commute (f i) (f j))
    (φ : MvPolynomial ι R →ₐ[R] A) (hφ : ∀ i, φ (X i) = f i) : φ = aevalOfCommute f hf :=
  MvPolynomial.algHom_ext fun i ↦ by rw [hφ, aevalOfCommute_X]

/-- In a commutative algebra, `aevalOfCommute` is `aeval`. -/
theorem aevalOfCommute_eq_aeval {B : Type*} [CommSemiring B] [Algebra R B] (f : ι → B) :
    aevalOfCommute f (fun i j ↦ Commute.all (f i) (f j)) = aeval (R := R) f :=
  MvPolynomial.algHom_ext fun i ↦ by rw [aevalOfCommute_X, aeval_X]

variable {V : Type*} [AddCommMonoid V] [Module R V]

/-- The module structure over the polynomial ring `MvPolynomial ι R` on an `R`-module `V` with a
pairwise commuting family `T` of endomorphisms: `X i` acts by `T i`.  Reducible, as
`Module.compHom`: it is a non-instance used as a local instance. -/
noncomputable abbrev moduleOfCommute (T : ι → Module.End R V) (hT : ∀ i j, Commute (T i) (T j)) :
    Module (MvPolynomial ι R) V :=
  Module.compHom V (aevalOfCommute T hT).toRingHom

/-- For the module structure over the polynomial ring given by a pairwise commuting family `T` of
endomorphisms of `V`, a polynomial `p` acts by its value at `T`, an endomorphism of `V`. -/
theorem moduleOfCommute_smul_def (T : ι → Module.End R V) (hT : ∀ i j, Commute (T i) (T j))
    (p : MvPolynomial ι R) (v : V) :
    letI := moduleOfCommute T hT
    p • v = aevalOfCommute T hT p v :=
  rfl

/-- For the module structure over the polynomial ring given by a pairwise commuting family `T` of
endomorphisms of `V`, the variable `X i` acts by `T i`. -/
theorem moduleOfCommute_X_smul (T : ι → Module.End R V) (hT : ∀ i j, Commute (T i) (T j))
    (i : ι) (v : V) :
    letI := moduleOfCommute T hT
    (X i : MvPolynomial ι R) • v = T i v := by
  rw [moduleOfCommute_smul_def, aevalOfCommute_X]

/-- For the module structure over the polynomial ring over `R` given by a pairwise commuting family
of endomorphisms of the `R`-module `V`, the constant `r` acts by the multiplication by `r` of the
`R`-module `V`. -/
theorem moduleOfCommute_C_smul (T : ι → Module.End R V) (hT : ∀ i j, Commute (T i) (T j))
    (r : R) (v : V) :
    letI := moduleOfCommute T hT
    (C r : MvPolynomial ι R) • v = r • v := by
  rw [moduleOfCommute_smul_def, aevalOfCommute_C, Module.algebraMap_end_apply]

/-- A submodule over the polynomial ring is stable under the endomorphisms `T i`. -/
theorem moduleOfCommute_apply_mem (T : ι → Module.End R V) (hT : ∀ i j, Commute (T i) (T j))
    (N : letI := moduleOfCommute T hT; Submodule (MvPolynomial ι R) V) (i : ι) {v : V}
    (hv : v ∈ N) : T i v ∈ N := by
  rw [← moduleOfCommute_X_smul T hT]
  exact N.smul_mem _ hv

/-- The action of the polynomial ring extends that of the coefficients. -/
theorem isScalarTower_moduleOfCommute (T : ι → Module.End R V)
    (hT : ∀ i j, Commute (T i) (T j)) :
    letI := moduleOfCommute T hT
    IsScalarTower R (MvPolynomial ι R) V :=
  letI := moduleOfCommute T hT
  ⟨fun r p v ↦ by
    rw [moduleOfCommute_smul_def, moduleOfCommute_smul_def, map_smul, LinearMap.smul_apply]⟩

/-- An `R`-submodule stable under the commuting endomorphisms `T i` is stable under the action of
the polynomial ring. -/
theorem moduleOfCommute_smul_mem (T : ι → Module.End R V) (hT : ∀ i j, Commute (T i) (T j))
    (N : Submodule R V) (hN : ∀ i, ∀ v ∈ N, T i v ∈ N) (p : MvPolynomial ι R) {v : V}
    (hv : v ∈ N) :
    letI := moduleOfCommute T hT
    p • v ∈ N := by
  let := moduleOfCommute T hT
  induction p using MvPolynomial.induction_on generalizing v with
  | C r =>
    rw [moduleOfCommute_C_smul]
    exact N.smul_mem r hv
  | add p q hp hq =>
    rw [add_smul]
    exact N.add_mem (hp hv) (hq hv)
  | mul_X p i hp =>
    rw [mul_smul, moduleOfCommute_X_smul]
    exact hp (hN i v hv)

/-- The submodule over the polynomial ring with the elements of an `R`-submodule stable under the
commuting endomorphisms `T i`. -/
noncomputable def submoduleOfCommute (T : ι → Module.End R V) (hT : ∀ i j, Commute (T i) (T j))
    (N : Submodule R V) (hN : ∀ i, ∀ v ∈ N, T i v ∈ N) :
    letI := moduleOfCommute T hT
    Submodule (MvPolynomial ι R) V :=
  letI := moduleOfCommute T hT
  { N with smul_mem' := fun p _ hv ↦ moduleOfCommute_smul_mem T hT N hN p hv }

/-- The submodule over the polynomial ring defined by an `R`-submodule `N` that is stable under the
commuting endomorphisms `T i` has the same elements as `N`. -/
@[simp]
theorem mem_submoduleOfCommute (T : ι → Module.End R V) (hT : ∀ i j, Commute (T i) (T j))
    (N : Submodule R V) (hN : ∀ i, ∀ v ∈ N, T i v ∈ N) (v : V) :
    v ∈ submoduleOfCommute T hT N hN ↔ v ∈ N :=
  Iff.rfl

/-- For commuting endomorphisms `T' j` and a map `e : ι → ι'`, the polynomial `rename e p` acts by
`T'` as `p` acts by `T' ∘ e`. -/
theorem moduleOfCommute_rename_smul {ι' : Type*} (T' : ι' → Module.End R V)
    (hT' : ∀ i j, Commute (T' i) (T' j)) (e : ι → ι') (p : MvPolynomial ι R) (v : V) :
    (letI := moduleOfCommute T' hT'; rename e p • v) =
      (letI := moduleOfCommute (fun i ↦ T' (e i)) fun i j ↦ hT' (e i) (e j); p • v) :=
  congrArg (fun φ : MvPolynomial ι R →ₐ[R] Module.End R V ↦ φ p v)
    (eq_aevalOfCommute (fun i ↦ T' (e i)) (fun i j ↦ hT' (e i) (e j))
      ((aevalOfCommute T' hT').comp (rename e)) fun i ↦ by simp)

/-- A linear map which intertwines two commuting families of endomorphisms is linear over the
polynomial ring. -/
theorem map_moduleOfCommute_smul {W : Type*} [AddCommMonoid W] [Module R W]
    (T : ι → Module.End R V) (hT : ∀ i j, Commute (T i) (T j)) (S : ι → Module.End R W)
    (hS : ∀ i j, Commute (S i) (S j)) (ρ : V →ₗ[R] W) (hρ : ∀ i v, ρ (T i v) = S i (ρ v))
    (p : MvPolynomial ι R) (v : V) :
    ρ (letI := moduleOfCommute T hT; p • v) = (letI := moduleOfCommute S hS; p • ρ v) := by
  let := moduleOfCommute T hT
  let := moduleOfCommute S hS
  induction p using MvPolynomial.induction_on generalizing v with
  | C r => rw [moduleOfCommute_C_smul, moduleOfCommute_C_smul, map_smul]
  | add p q hp hq => rw [add_smul, add_smul, map_add, hp, hq]
  | mul_X p i hp =>
    rw [mul_smul, mul_smul, hp, moduleOfCommute_X_smul, moduleOfCommute_X_smul, hρ]

/-- A surjective linear map which intertwines two commuting families of endomorphisms preserves
finiteness over the polynomial ring. -/
theorem finite_moduleOfCommute_of_surjective {W : Type*} [AddCommMonoid W] [Module R W]
    (T : ι → Module.End R V)
    (hT : ∀ i j, Commute (T i) (T j)) (S : ι → Module.End R W) (hS : ∀ i j, Commute (S i) (S j))
    (ρ : V →ₗ[R] W) (hρ : ∀ i v, ρ (T i v) = S i (ρ v)) (hρ' : Function.Surjective ρ)
    (h : letI := moduleOfCommute T hT; Module.Finite (MvPolynomial ι R) V) :
    letI := moduleOfCommute S hS; Module.Finite (MvPolynomial ι R) W := by
  let := moduleOfCommute T hT
  let := moduleOfCommute S hS
  exact Module.Finite.of_surjective
    ({ ρ with map_smul' := map_moduleOfCommute_smul T hT S hS ρ hρ } : V →ₗ[MvPolynomial ι R] W) hρ'

section ChangeOfRings

variable {S : Type*} [CommSemiring S] [Algebra S R] [Module S V] [IsScalarTower S R V] {ι' : Type*}

/-- Let `V` be a module over an `S`-algebra `R`, with commuting `R`-linear endomorphisms `T' j` and
commuting `S`-linear endomorphisms `T i`, each of which is one of the `T' j`.  A subset of `V` which
generates `V` over the polynomial ring with coefficients in `S` on the `T i` generates it over the
polynomial ring with coefficients in `R` on the `T' j`. -/
theorem span_moduleOfCommute_eq_top_of_isScalarTower (T : ι → Module.End S V)
    (hT : ∀ i j, Commute (T i) (T j)) (T' : ι' → Module.End R V)
    (hT' : ∀ i j, Commute (T' i) (T' j)) (e : ι → ι') (h : ∀ i v, T i v = T' (e i) v)
    (s : Set V) (hs : letI := moduleOfCommute T hT; Submodule.span (MvPolynomial ι S) s = ⊤) :
    letI := moduleOfCommute T' hT'
    Submodule.span (MvPolynomial ι' R) s = ⊤ := by
  let := moduleOfCommute T' hT'
  have := isScalarTower_moduleOfCommute T' hT'
  refine Submodule.eq_top_iff'.2 fun v ↦ ?_
  let N : Submodule S V :=
    ((Submodule.span (MvPolynomial ι' R) s).restrictScalars R).restrictScalars S
  have hN : ∀ i, ∀ v ∈ N, T i v ∈ N := fun i v hv ↦ by
    rw [h]
    exact moduleOfCommute_apply_mem T' hT' _ (e i) hv
  let := moduleOfCommute T hT
  have hv : v ∈ Submodule.span (MvPolynomial ι S) s := hs ▸ Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem v hv => exact Submodule.subset_span hv
  | zero => exact N.zero_mem
  | add v w _ _ hv hw => exact N.add_mem hv hw
  | smul p v _ hv => exact moduleOfCommute_smul_mem T hT N hN p hv

end ChangeOfRings

end MvPolynomial
