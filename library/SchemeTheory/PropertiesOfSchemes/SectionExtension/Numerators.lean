/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.Data.Fintype.Order

/-!
# Compatible numerators over an affine open cover

Let `V i` be finitely many affine opens of a scheme `X` with quasi-compact intersections, `U` an
open and `f i` a function on `V i` whose basic open is `U ⊓ V i`. A function `g` on `U` extends to
the `V i` after multiplication by a power of the `f i`.

## Main results

* `AlgebraicGeometry.Scheme.exists_numerators`: if `f i = f j * w i j` on `V i ⊓ V j`, then there
  are such extensions `y i` of `g * f i ^ (n + 1)` with `y i = y j * w i j ^ (n + 1)`.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

local notation "res[" h ", " x "]" => X.presheaf.map (Quiver.Hom.op (homOfLE h)) x

/-- Let the basic open of a function `f` on an affine open `V` be `U ⊓ V`. For every function `g` on
`U` and every large `k`, the function `f ^ k * g` on `U ⊓ V` extends to `V`. -/
theorem exists_res_eq_pow_mul {U V : X.Opens} (hV : IsAffineOpen V) (f : Γ(X, V))
    (hf : X.basicOpen f = U ⊓ V) (g : Γ(X, U)) :
    ∃ n : ℕ, ∀ k ≥ n, ∃ z : Γ(X, V), res[(inf_le_right : U ⊓ V ≤ V), z] =
      res[(inf_le_right : U ⊓ V ≤ V), f] ^ k * res[(inf_le_left : U ⊓ V ≤ U), g] := by
  obtain ⟨n, y, hy⟩ :=
    exists_eq_pow_mul_of_isAffineOpen X V hV f res[hf.le.trans inf_le_left, g]
  refine ⟨n, fun k hk ↦ ⟨f ^ (k - n) * y, ?_⟩⟩
  have h := congrArg (X.presheaf.map (homOfLE hf.ge).op) hy
  simp only [TopCat.Presheaf.restrictOpenCommRingCat_apply, map_mul, map_pow,
    ← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp] at h ⊢
  rw [h, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]

/-- Let `V ⊓ V'` be quasi-compact, and let `f = f' * w` there, for functions `f` on `V` and `f'` on
`V'` whose basic opens are `U ⊓ V` and `U ⊓ V'`. If `z` and `z'` extend `f ^ k * g` and
`f' ^ k * g`, then a power of `f` annihilates `z - z' * w ^ k` on `V ⊓ V'`. -/
theorem exists_pow_mul_sub_eq_zero {U V V' : X.Opens} (hVV : IsCompact (V ⊓ V' : X.Opens).1)
    (f : Γ(X, V)) (f' : Γ(X, V')) (hf : X.basicOpen f = U ⊓ V) (w : Γ(X, V ⊓ V'))
    (hw : res[(inf_le_left : V ⊓ V' ≤ V), f] = res[(inf_le_right : V ⊓ V' ≤ V'), f'] * w)
    (g : Γ(X, U)) (k : ℕ) (z : Γ(X, V)) (z' : Γ(X, V'))
    (hz : res[(inf_le_right : U ⊓ V ≤ V), z] =
      res[(inf_le_right : U ⊓ V ≤ V), f] ^ k * res[(inf_le_left : U ⊓ V ≤ U), g])
    (hz' : res[(inf_le_right : U ⊓ V' ≤ V'), z'] =
      res[(inf_le_right : U ⊓ V' ≤ V'), f'] ^ k * res[(inf_le_left : U ⊓ V' ≤ U), g]) :
    ∃ n : ℕ, res[(inf_le_left : V ⊓ V' ≤ V), f] ^ n * (res[(inf_le_left : V ⊓ V' ≤ V), z] -
      res[(inf_le_right : V ⊓ V' ≤ V'), z'] * w ^ k) = 0 := by
  refine exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact X hVV _ _ ?_
  have hB := X.basicOpen_le res[(inf_le_left : V ⊓ V' ≤ V), f]
  have hBU : X.basicOpen res[(inf_le_left : V ⊓ V' ≤ V), f] ≤ U := by
    rw [X.basicOpen_res, hf]
    exact inf_le_right.trans inf_le_left
  have h := congrArg (X.presheaf.map (homOfLE (le_inf hBU (hB.trans inf_le_left))).op) hz
  have h' := congrArg (X.presheaf.map (homOfLE (le_inf hBU (hB.trans inf_le_right))).op) hz'
  have hwB := congrArg (X.presheaf.map (homOfLE hB).op) hw
  simp only [TopCat.Presheaf.restrictOpenCommRingCat_apply, map_mul, map_pow, map_sub,
    ← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp] at h h' hwB ⊢
  rw [h, h', hwB]
  ring

variable {ι : Type*} [Finite ι] {V : ι → X.Opens} {U : X.Opens}

/-- Let `V i` be finitely many affine opens with quasi-compact intersections and `f i` functions on
the `V i` with basic opens `U ⊓ V i` and `f i = f j * w i j` on `V i ⊓ V j`. For every function `g`
on `U` there are an exponent `m ≥ 1` and extensions `y i` of `g * f i ^ m` to `V i` with
`y i = y j * w i j ^ m` on `V i ⊓ V j`. -/
theorem exists_numerators (hV : ∀ i, IsAffineOpen (V i))
    (hVV : ∀ i j, IsCompact (V i ⊓ V j : X.Opens).1) (f : ∀ i, Γ(X, V i))
    (hf : ∀ i, X.basicOpen (f i) = U ⊓ V i) (w : ∀ i j, Γ(X, V i ⊓ V j))
    (hw : ∀ i j, res[(inf_le_left : V i ⊓ V j ≤ V i), f i] =
      res[(inf_le_right : V i ⊓ V j ≤ V j), f j] * w i j) (g : Γ(X, U)) :
    ∃ (n : ℕ) (y : ∀ i, Γ(X, V i)),
      (∀ i, res[(inf_le_right : U ⊓ V i ≤ V i), y i] = res[(inf_le_left : U ⊓ V i ≤ U), g] *
        res[(inf_le_right : U ⊓ V i ≤ V i), f i] ^ (n + 1)) ∧
      ∀ i j, res[(inf_le_left : V i ⊓ V j ≤ V i), y i] =
        res[(inf_le_right : V i ⊓ V j ≤ V j), y j] * w i j ^ (n + 1) := by
  choose e he using fun i ↦ exists_res_eq_pow_mul (hV i) (f i) (hf i) g
  obtain ⟨k, hk⟩ := Finite.exists_le e
  choose z hz using fun i ↦ he i k (hk i)
  choose m hm using fun i j ↦ exists_pow_mul_sub_eq_zero (hVV i j) (f i) (f j) (hf i) (w i j)
    (hw i j) g k (z i) (z j) (hz i) (hz j)
  obtain ⟨q, hq⟩ := Finite.exists_le fun p : ι × ι ↦ m p.1 p.2
  refine ⟨k + q, fun i ↦ f i ^ (q + 1) * z i, fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [map_mul, map_pow, hz i]
    ring
  · have h := hm i j
    rw [mul_sub, sub_eq_zero] at h
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le ((hq (i, j)).trans (Nat.le_succ q))
    simp only [Nat.succ_eq_add_one] at hr
    rw [map_mul, map_pow, map_mul, map_pow, hr, pow_add, mul_right_comm, h, hw i j,
      show k + q + 1 = k + (m i j + r) by lia]
    ring

end AlgebraicGeometry.Scheme
