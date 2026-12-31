/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Preliminaries.CommutativeAlgebra.MonoidAlgebra.Characters
public import SchemeTheory.ToricSchemes.ConeDuality
public import SchemeTheory.ToricSchemes.Variety.Basic
import Preliminaries.CommutativeAlgebra.MonoidAlgebra.UniqueFactorization

/-!
# Stable subalgebras of the group algebra of a lattice

A subalgebra of $k[M]$ that is stable under the points of the torus is $k[S]$ for a submonoid `S`
of `M`.  If it is of finite type, normal and has the same fraction field as $k[M]$, it is
$k[σ^∨ ∩ M]$ for a unique strongly convex rational cone `σ`.

## Main results

* `DCAG.Toric.exists_eq_monoidSubalgebra`: a stable subalgebra is $k[S]$.
* `DCAG.Toric.existsUnique_isRationalCone_eq_monoidSubalgebra`: a stable normal subalgebra
  of finite type with fraction field $k(M)$ is $k[σ^∨ ∩ M]$ for a unique cone `σ`.

## Tags

toric variety, rational cone, monoid algebra
-/

@[expose] public section

open AddMonoidAlgebra
open scoped TensorProduct

namespace DCAG.Toric

section Monoid

variable {k : Type*} [CommSemiring k] [Nontrivial k] {M : Type*} [AddCommMonoid M]

@[simp]
theorem single_one_mem_monoidSubalgebra {S : AddSubmonoid M} {m : M} :
    (single m 1 : AddMonoidAlgebra k M) ∈ monoidSubalgebra k S ↔ m ∈ S := by
  classical
  simp [mem_monoidSubalgebra, Set.subset_def]

/-- A submonoid `S` is determined by the subalgebra $k[S]$. -/
theorem monoidSubalgebra_injective :
    Function.Injective (monoidSubalgebra k : AddSubmonoid M → Subalgebra k _) := fun S T h ↦
  SetLike.ext fun m ↦ by
    rw [← single_one_mem_monoidSubalgebra (k := k), h, single_one_mem_monoidSubalgebra]

end Monoid

variable {k : Type*} [Field k] {M : Type*} [AddCommGroup M]

/-- If $k[S]$ is an algebra of finite type over the field `k`, then the monoid `S` is finitely
generated. -/
theorem fg_of_finiteType_monoidSubalgebra {S : AddSubmonoid M}
    [Algebra.FiniteType k (monoidSubalgebra k S)] : AddSubmonoid.FG S := by
  have hinj : Function.Injective (mapDomainAlgHom k k S.subtype) :=
    mapDomain_injective Subtype.val_injective
  have : Algebra.FiniteType k (AddMonoidAlgebra k S) :=
    .equiv ‹_› (AlgEquiv.ofInjective _ hinj).symm
  exact (AddMonoid.fg_iff_addSubmonoid_fg S).1 (fg_of_finiteType (R := k))

/-- A subalgebra of $k[M]$ that is stable under all rescalings of the monomials is $k[S]$ for a
submonoid `S` of `M`. -/
theorem exists_eq_monoidSubalgebra [Infinite k] [Module.Free ℤ M]
    {A : Subalgebra k (AddMonoidAlgebra k M)}
    (hA : ∀ (t : Multiplicative M →* k), ∀ f ∈ A, rescale t f ∈ A) :
    ∃ S : AddSubmonoid M, A = monoidSubalgebra k S := by
  let S : AddSubmonoid M :=
    { carrier := {m | (single m 1 : AddMonoidAlgebra k M) ∈ A}
      zero_mem' := one_mem A
      add_mem' h h' := by simpa [single_mul_single] using A.mul_mem h h' }
  refine ⟨S, SetLike.ext fun f ↦
    ((mem_monoidSubalgebra k).trans ⟨fun h ↦ ?_, fun hf m hm ↦ ?_⟩).symm⟩
  · have : f = ∑ m ∈ f.coeff.support, f.coeff m • (single m 1 : AddMonoidAlgebra k M) := by
      conv_lhs => rw [← sum_coeff_single f]
      simp [Finsupp.sum]
    rw [this]
    exact sum_mem fun m hm ↦ A.smul_mem (h hm) _
  · exact single_mem_of_forall_rescale_mem (V := A.toSubmodule) hA hf hm

/-- If every element of `M` is a quotient of two elements of $k[S]$, then `S` generates the group
`M`. -/
theorem closure_eq_top_of_forall_exists_mul_mem {S : AddSubmonoid M}
    (h : ∀ u : M, ∃ b ∈ monoidSubalgebra k S, b ≠ 0 ∧ single u 1 * b ∈ monoidSubalgebra k S) :
    AddSubgroup.closure (S : Set M) = ⊤ := by
  refine eq_top_iff.2 fun u _ ↦ ?_
  obtain ⟨b, hb, hb0, hub⟩ := h u
  obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.2 fun h ↦ hb0 (coeff_injective h)
  have h1 : m ∈ S := (mem_monoidSubalgebra k).1 hb hm
  have h2 : u + m ∈ S := by
    refine (mem_monoidSubalgebra k).1 hub (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 ?_))
    rw [coeff_single_mul_add, one_mul]
    exact Finsupp.mem_support_iff.1 hm
  rw [← add_sub_cancel_right u m]
  exact sub_mem (AddSubgroup.subset_closure h2) (AddSubgroup.subset_closure h1)

/-- A subalgebra `A` of $k[M]$ that is stable under all rescalings of the monomials, of finite type
over `k` and integrally closed, and for which every monomial is a quotient of two elements of `A`,
is $k[σ^∨ ∩ M]$ for exactly one strongly convex rational cone `σ`. -/
theorem existsUnique_isRationalCone_eq_monoidSubalgebra (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Module.Free ℤ M] [Module.Finite ℤ M] [Infinite k]
    {A : Subalgebra k (AddMonoidAlgebra k M)} [Algebra.FiniteType k A] [IsIntegrallyClosed A]
    (hA : ∀ (t : Multiplicative M →* k), ∀ f ∈ A, rescale t f ∈ A)
    (hfrac : ∀ u : M, ∃ b ∈ A, b ≠ 0 ∧ single u 1 * b ∈ A) :
    ∃! σ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M),
      IsRationalCone σ ∧ A = monoidSubalgebra k (dualMonoid σ) := by
  obtain ⟨S, rfl⟩ := exists_eq_monoidSubalgebra hA
  have hsat (n : ℕ) (u : M) (hn : 0 < n) (h : n • u ∈ S) : u ∈ S := by
    have := isDomain k M
    obtain ⟨b, hb, hb0, hub⟩ := hfrac u
    have h1 : (⟨b, hb⟩ : monoidSubalgebra k S) ^ n ∣ ⟨_, hub⟩ ^ n :=
      ⟨⟨single (n • u) 1, single_one_mem_monoidSubalgebra.2 h⟩, Subtype.ext <| by
        simp [mul_pow, single_pow, mul_comm]⟩
    obtain ⟨c, hc⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff hn.ne').1 h1
    have h2 : single u 1 = (c : AddMonoidAlgebra k M) :=
      mul_right_cancel₀ hb0 ((congrArg Subtype.val hc).trans (mul_comm _ _))
    exact single_one_mem_monoidSubalgebra.1 (h2 ▸ c.2)
  obtain ⟨σ, ⟨h1, h2⟩, h3⟩ := existsUnique_isRationalCone_dualMonoid_eq K
    (fg_of_finiteType_monoidSubalgebra (k := k))
    (closure_eq_top_of_forall_exists_mul_mem hfrac) hsat
  exact ⟨σ, ⟨h1, by rw [h2]⟩, fun τ hτ ↦ h3 τ ⟨hτ.1, (monoidSubalgebra_injective hτ.2).symm⟩⟩

end DCAG.Toric
