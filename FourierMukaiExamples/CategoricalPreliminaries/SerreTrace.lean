/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.CategoryTheory.Linear.SerreTrace
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Trace

/-!
# Example: Serre duality for vector spaces

For a field `k`, a finite-dimensional vector space `P` and a vector space `Q`, the trace
$\operatorname{tr}(g \circ s)$ of $s \colon P \to Q$ followed by $g \colon Q \to P$ identifies
$\operatorname{Hom}(Q, P)$ with the dual of $\operatorname{Hom}(P, Q)$.  This is Serre duality on
the point $\operatorname{Spec} k$, and an example of `CategoryTheory.IsSerreTrace`.

## Main definitions

* `FourierMukai.Examples.homTrace`: the trace of an endomorphism of a finite-dimensional space.

## Main results

* `FourierMukai.Examples.bijective_trace_comp`: the pairing by the trace is perfect.
* `FourierMukai.Examples.isSerreTrace_homTrace`: the traces are a Serre trace for the inclusion of
  the finite-dimensional vector spaces.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace FourierMukai.Examples

variable (k : Type u) [Field k]

/-- The trace of an endomorphism of a finite-dimensional vector space, as a linear form. -/
def homTrace (P : (ModuleCat.isFG.{u} k).FullSubcategory) :
    Module.Dual k (P.obj ⟶ (ModuleCat.isFG k).ι.obj P) :=
  LinearMap.trace k P.obj ∘ₗ (ModuleCat.homLinearEquiv (S := k)).toLinearMap

/-- `homTrace` is the trace of the underlying linear map. -/
theorem homTrace_apply (P : (ModuleCat.isFG.{u} k).FullSubcategory) (f : P.obj ⟶ P.obj) :
    homTrace k P f = LinearMap.trace k P.obj f.hom := rfl

variable {k}

/-- For a finite-dimensional vector space `M` and a vector space `N`, the pairing
$(g, s) \mapsto \operatorname{tr}(g \circ s)$ identifies $\operatorname{Hom}(N, M)$ with the dual of
$\operatorname{Hom}(M, N)$. -/
theorem bijective_trace_comp (M N : Type u) [AddCommGroup M] [Module k M] [Module.Finite k M]
    [AddCommGroup N] [Module k N] :
    Function.Bijective fun g : N →ₗ[k] M ↦
      (LinearMap.trace k M ∘ₗ LinearMap.compRight k g : Module.Dual k (M →ₗ[k] N)) := by
  have hr (g : N →ₗ[k] M) (φ : Module.Dual k M) (y : N) :
      LinearMap.trace k M (g ∘ₗ φ.smulRight y) = φ (g y) := by
    have h : g ∘ₗ φ.smulRight y = φ.smulRight (g y) := LinearMap.ext fun _ ↦ map_smul g _ _
    rw [h, LinearMap.trace_smulRight]
  refine ⟨fun g g' h ↦ LinearMap.ext fun y ↦ ?_, fun l ↦ ?_⟩
  · refine (Module.evalEquiv k M).injective (LinearMap.ext fun φ ↦ ?_)
    exact (hr g φ y).symm.trans ((LinearMap.congr_fun h (φ.smulRight y)).trans (hr g' φ y))
  · let g : N →ₗ[k] M := (Module.evalEquiv k M).symm.toLinearMap ∘ₗ
      LinearMap.flip ((LinearMap.compRight k l) ∘ₗ LinearMap.smulRightₗ)
    have hg (φ : Module.Dual k M) (y : N) : φ (g y) = l (φ.smulRight y) :=
      Module.apply_evalEquiv_symm_apply k M φ _
    let b := Module.finBasis k M
    refine ⟨g, LinearMap.ext fun s ↦ ?_⟩
    have hs : s = ∑ i, (b.coord i).smulRight (s (b i)) :=
      b.ext fun j ↦ by simp [Finsupp.single_apply]
    rw [hs, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (hr g _ _).trans (hg _ _)

/-- The traces of endomorphisms are a Serre trace for the inclusion of the finite-dimensional vector
spaces into all vector spaces. -/
theorem isSerreTrace_homTrace : IsSerreTrace (ModuleCat.isFG.{u} k).ι (homTrace k) where
  bijective P Q := by
    have : Module.Finite k P.obj := P.property
    have h := bijective_trace_comp (k := k) P.obj Q
    exact ((ModuleCat.homLinearEquiv (S := k) (M := P.obj) (N := Q)).dualMap.bijective.comp h).comp
      ModuleCat.homEquiv.bijective
  comp_map {P P'} p h := by
    have : Module.Finite k P.obj := P.property
    have : Module.Finite k P'.obj := P'.property
    exact LinearMap.trace_comp_comm' (R := k) (M := P'.obj) (N := P.obj) h.hom p.hom.hom

end FourierMukai.Examples
