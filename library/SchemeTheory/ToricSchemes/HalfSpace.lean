/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.DualConeRing

import SchemeTheory.ToricSchemes.MonoidRing

/-!
# The monoid ring of a half-space

Let `w` be a nonzero linear form on a lattice `M`.  In the ring of the half-space
$\{u ∈ M : w(u) ≥ 0\}$ the elements $χ^u$ with $w(u) > 0$ span the ideal of the divisor of the
one-dimensional cone through `w`.

## Main definitions

* `DCAG.Toric.halfSpace`: the half-space of a linear form.
* `DCAG.Toric.boundaryHom`: the restriction to the divisor.

## Main results

* `DCAG.Toric.boundaryHom_eq_zero_iff`: the ideal of the divisor.
* `DCAG.Toric.isNoetherianRing_halfSpace`: the ring is Noetherian.

## Tags

toric variety, monoid ring, half-space
-/

@[expose] public section

open Module AddMonoidAlgebra

universe u

namespace DCAG.Toric

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] (w : Dual ℤ M)

/-- The half-space $\{u ∈ M : w(u) ≥ 0\}$ of a linear form `w` on `M`. -/
def halfSpace : AddSubmonoid M := (AddSubmonoid.nonneg ℤ).comap w.toAddMonoidHom

/-- `u` lies in the half-space of `w` if and only if $w(u) ≥ 0$. -/
@[simp]
theorem mem_halfSpace {u : M} : u ∈ halfSpace w ↔ 0 ≤ w u := .rfl

open scoped Classical in
variable (k) in
/-- The homomorphism from the ring of the half-space of `w` to $k[M]$ that sends $χ^u$ to $χ^u$ if
$w(u) = 0$ and to `0` if $w(u) > 0$. -/
noncomputable def boundaryHom : k[halfSpace w] →ₐ[k] k[M] :=
  AddMonoidAlgebra.lift k k[M] (halfSpace w)
    { toFun u := if w (u.toAdd : M) = 0 then single (u.toAdd : M) 1 else 0
      map_one' := by simp [one_def]
      map_mul' u v := by
        have hu : 0 ≤ w (u.toAdd : M) := u.toAdd.2
        have hv : 0 ≤ w (v.toAdd : M) := v.toAdd.2
        have : w (u.toAdd : M) + w (v.toAdd : M) = 0 ↔
            w (u.toAdd : M) = 0 ∧ w (v.toAdd : M) = 0 := by
          lia
        simp only [toAdd_mul, AddSubmonoid.coe_add, map_add, this]
        split_ifs <;> simp_all [single_mul_single] }

/-- The coefficients of the image under `boundaryHom`. -/
theorem coeff_boundaryHom (f : k[halfSpace w]) (u : halfSpace w) :
    (boundaryHom k w f).coeff u = if w u = 0 then f.coeff u else 0 := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, coeff_add, Finsupp.add_apply, hx, hy]; split_ifs <;> simp
  | single n c =>
    simp only [boundaryHom, lift_single, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    by_cases h : n = u
    · subst h; split_ifs <;> simp
    · have h' : (n : M) ≠ u := fun h' ↦ h (Subtype.ext h')
      split_ifs <;> simp [h, h']

/-- The kernel of `boundaryHom` is spanned by the $χ^u$ with $w(u) > 0$. -/
theorem boundaryHom_eq_zero_iff {f : k[halfSpace w]} :
    boundaryHom k w f = 0 ↔ ∀ u ∈ f.coeff.support, 0 < w u := by
  constructor
  · intro h u hu
    refine (u.2 : 0 ≤ w u).lt_of_ne' fun h0 ↦ Finsupp.mem_support_iff.1 hu ?_
    have := coeff_boundaryHom w f u
    rwa [h, ite_eq_left h0, eq_comm] at this
  · intro h
    rw [← sum_coeff_single f, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    simp [boundaryHom, (h u hu).ne']

/-- The ring of a half-space is Noetherian. -/
theorem isNoetherianRing_halfSpace [Module.Finite ℤ M] : IsNoetherianRing k[halfSpace w] := by
  have := finiteType_addMonoidAlgebra (S := halfSpace w) (w := fun _ : Unit ↦ w) k (by
    simp [mem_halfSpace])
  exact Algebra.FiniteType.isNoetherianRing k _

end DCAG.Toric
