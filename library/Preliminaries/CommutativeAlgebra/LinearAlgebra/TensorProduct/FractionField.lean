/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.FractionalIdeal.Operations

/-!
# Lattices in tensor products over the fraction field

Let `R` be a domain with fraction field `K`, and `V`, `W` vector spaces over `K`.

## Main results

* `Submodule.FG.exists_eq_span_singleton`: over a principal ideal domain, a finitely generated
  `R`-submodule of a one-dimensional `V` is cyclic.
* `TensorProduct.injective_mk_of_ne_zero`: `w ↦ ζ ⊗ w` is injective for `ζ ≠ 0`.
-/

public section

open TensorProduct

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K]
  {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  {W : Type*} [AddCommGroup W] [Module K W]

/-- Over a principal ideal domain with fraction field `K`, a finitely generated submodule of a
one-dimensional `K`-vector space is cyclic. -/
theorem Submodule.FG.exists_eq_span_singleton [IsDomain R] [IsPrincipalIdealRing R]
    [IsFractionRing R K] (hV : Module.finrank K V = 1) {A : Submodule R V} (hA : A.FG) :
    ∃ ζ : V, A = Submodule.span R {ζ} := by
  have : Module.Finite K V := Module.finite_of_finrank_eq_succ hV
  let e := (LinearEquiv.ofFinrankEq V K (hV.trans (Module.finrank_self K).symm)).restrictScalars R
  let I : FractionalIdeal (nonZeroDivisors R) K :=
    ⟨A.map e.toLinearMap, FractionalIdeal.isFractional_of_fg (hA.map _)⟩
  obtain ⟨x, hx⟩ := (inferInstance : (I : Submodule R K).IsPrincipal)
  refine ⟨e.symm x, Submodule.map_injective_of_injective e.injective ?_⟩
  rw [Submodule.map_span, Set.image_singleton]
  exact hx.trans (by simp)

namespace TensorProduct

omit [Module R V] [IsScalarTower R K V] in
/-- For a nonzero `ζ` in a vector space `V`, the map `W → V ⊗ W`, `w ↦ ζ ⊗ w`, is injective. -/
theorem injective_mk_of_ne_zero {ζ : V} (hζ : ζ ≠ 0) :
    Function.Injective (TensorProduct.mk K V W ζ) := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hζ
  refine Function.LeftInverse.injective (g := TensorProduct.lid K W ∘ₗ f.rTensor W) fun w ↦ ?_
  simp [hf]

end TensorProduct
