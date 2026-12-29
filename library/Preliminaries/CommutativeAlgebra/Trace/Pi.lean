/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Trace.Basic

/-!
# The trace form of a finite product of fields

## Main results

* `Algebra.existsUnique_forall_eq_trace_mul`: in characteristic zero the trace of a finite product
  of fields over `K` generates its `K`-linear forms, as Mathlib's
  `Algebra.traceForm_nondegenerate` says for one field.
-/

public section

variable {K ι : Type*} [Field K] {L : ι → Type*} [∀ i, CommRing (L i)]
  [Algebra K (∀ i, L i)] [Module.Finite K (∀ i, L i)]

/-- Let the product of the rings $L_i$ be a `K`-algebra.  The trace of an element with one nonzero
component is the trace of this component. -/
theorem Algebra.trace_pi_single [DecidableEq ι] (i : ι) [Algebra K (L i)]
    (h : ∀ k : K, algebraMap K (∀ i, L i) k i = algebraMap K (L i) k) (a : L i) :
    Algebra.trace K (∀ i, L i) (Pi.single i a) = Algebra.trace K (L i) a := by
  let p : (∀ i, L i) →ₗ[K] L i :=
    { toFun x := x i, map_add' _ _ := rfl
      map_smul' k x := by simp [Algebra.smul_def, h] }
  let s : L i →ₗ[K] (∀ i, L i) :=
    { toFun := Pi.single i, map_add' := Pi.single_add i
      map_smul' k x := funext fun j ↦ by
        rcases eq_or_ne j i with rfl | hj <;> simp [Algebra.smul_def, *] }
  have : Module.Finite K (L i) := .of_surjective p fun x ↦ ⟨Pi.single i x, by simp [p]⟩
  have h1 : Algebra.lmul K (∀ i, L i) (Pi.single i a) = s ∘ₗ Algebra.lmul K (L i) a ∘ₗ p :=
    LinearMap.ext fun x ↦ funext fun j ↦ by
      rcases eq_or_ne j i with rfl | hj <;> simp [s, p, *]
  have h2 : (Algebra.lmul K (L i) a ∘ₗ p) ∘ₗ s = Algebra.lmul K (L i) a :=
    LinearMap.ext fun x ↦ by simp [s, p]
  rw [Algebra.trace_apply, Algebra.trace_apply, h1, LinearMap.trace_comp_comm', h2]

/-- Let the finite `K`-algebra `L` be a product of fields, in characteristic zero.  Every `K`-linear
form on `L` is $x \mapsto \operatorname{Tr}_{L/K}(ax)$ for exactly one `a`. -/
theorem Algebra.existsUnique_forall_eq_trace_mul [CharZero K] (hL : ∀ i, IsField (L i))
    (f : (∀ i, L i) →ₗ[K] K) :
    ∃! a : ∀ i, L i, ∀ x, f x = Algebra.trace K (∀ i, L i) (a * x) := by
  classical
  let T : (∀ i, L i) →ₗ[K] Module.Dual K (∀ i, L i) := Algebra.traceForm K (∀ i, L i)
  have hT : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun a ha ↦ funext fun i ↦ ?_
    let : Algebra K (L i) := ((Pi.evalRingHom L i).comp (algebraMap K _)).toAlgebra
    have h (k : K) : algebraMap K (∀ i, L i) k i = algebraMap K (L i) k := rfl
    have : Module.Finite K (L i) := by
      let p : (∀ i, L i) →ₗ[K] L i :=
        { toFun x := x i, map_add' _ _ := rfl
          map_smul' k x := by simp [Algebra.smul_def, h] }
      exact .of_surjective p fun x ↦ ⟨Pi.single i x, by simp [p]⟩
    let : Field (L i) := (hL i).toField
    refine (traceForm_nondegenerate K (L i)).1 (a i) fun x ↦ ?_
    have h1 := LinearMap.congr_fun ha (Pi.single i x)
    have h2 : a * Pi.single i x = Pi.single i (a i * x) := by
      funext j
      rcases eq_or_ne j i with rfl | hj <;> simp [*]
    exact (Algebra.trace_pi_single i h (a i * x)).symm.trans ((congrArg _ h2.symm).trans h1)
  have hs : Function.Surjective T := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq).symm).1 hT
  obtain ⟨a, ha⟩ := hs f
  exact ⟨a, fun x ↦ (LinearMap.congr_fun ha x).symm, fun b hb ↦
    hT (LinearMap.ext fun x ↦ (hb x).symm.trans (LinearMap.congr_fun ha x).symm)⟩
