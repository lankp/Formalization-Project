/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Length over a base ring of a module over a local algebra

Let `R` be a local algebra over a commutative ring `k`, with residue field `κ`.  The length over
`k` of an `R`-module `M` is the length of `κ` over `k` times the length of `M` over `R`: a
composition series of `M` over `R` has all its factors isomorphic to `κ`.  When `k` is a field
and `κ` is finite over `k`, the dimension of `M` over `k` is `[κ : k]` times the length of `M`
over `R`.

## Main results

* `Module.length_eq_length_residueField_mul`: the formula for lengths.
* `Module.finrank_eq_finrank_residueField_mul`: the formula for dimensions over a field.
* `Module.finrank_eq_finrank_residueField_mul_of_linearEquiv`: the formula for the dimension of a
  `k`-vector space isomorphic over `k` to an `R`-module.
* `Module.finite_of_linearEquiv_of_length_ne_top`: such a vector space is finite-dimensional if
  the `R`-module has finite length.

## Implementation notes

Mathlib's `IsLocalRing.length_restrictScalars` is the formula for a local homomorphism of local
rings `k → R`, with the length of `κ` over the residue field of `k`.  Here `k` is any commutative
ring and the length of `κ` is taken over `k`.

AxiomMath has a statement like `Module.finrank_eq_finrank_residueField_mul` as
`AlgebraicGeometry.finrank_eq_length_mul_finrank_residueField_of_isLocalRing`
(`StacksFrontier.AlgebraicGeometry.Curves.RiemannHurwitzFormula`), which is not available to the
modules on Mathlib alone.
-/

public section

namespace Module

open IsLocalRing

variable (k R : Type*) [CommRing k] [CommRing R] [IsLocalRing R] [Algebra k R]

/-- The length over `k` of a module `M` of finite length over a local `k`-algebra `R` with
residue field `κ` is the length of `κ` over `k` times the length of `M` over `R`. -/
theorem length_eq_length_residueField_mul_of_isFiniteLength {M : Type*} [AddCommGroup M]
    [Module R M] (hM : IsFiniteLength R M) :
    ∀ [Module k M] [IsScalarTower k R M],
      Module.length k M = Module.length k (ResidueField R) * Module.length R M := by
  induction hM with
  | of_subsingleton =>
    intro _ _
    simp
  | @of_simple_quotient M _ _ N hN _ ih =>
    intro _ _
    obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hN
    obtain rfl : I = maximalIdeal R := IsLocalRing.eq_maximalIdeal hI
    have h₁ : Module.length k (M ⧸ N) = Module.length k (ResidueField R) :=
      (e.restrictScalars k).length_eq
    have h₂ : Module.length R (M ⧸ N) = 1 := Module.length_eq_one R (M ⧸ N)
    have hk := Module.length_eq_add_of_exact (N.subtype.restrictScalars k)
      (N.mkQ.restrictScalars k) N.injective_subtype N.mkQ_surjective
      (LinearMap.exact_subtype_mkQ N)
    have hR := Module.length_eq_add_of_exact N.subtype N.mkQ N.injective_subtype
      N.mkQ_surjective (LinearMap.exact_subtype_mkQ N)
    rw [hk, hR, ih, h₁, h₂, mul_add, mul_one]

variable (M : Type*) [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]

/-- The length over `k` of a module `M` over a local `k`-algebra `R` with residue field `κ` is
the length of `κ` over `k` times the length of `M` over `R`. -/
theorem length_eq_length_residueField_mul :
    Module.length k M = Module.length k (ResidueField R) * Module.length R M := by
  by_cases hM : IsFiniteLength R M
  · exact length_eq_length_residueField_mul_of_isFiniteLength k R hM
  · have hR : Module.length R M = ⊤ := by
      rwa [← not_ne_iff, Module.length_ne_top_iff]
    have hk : Module.length k M = ⊤ := by
      have h := Submodule.length_le_length_restrictScalars (R := R) k (⊤ : Submodule R M)
      rw [(Submodule.topEquiv (R := R) (M := M)).length_eq, hR, top_le_iff] at h
      rw [← h]
      exact ((Submodule.topEquiv (R := R) (M := M)).restrictScalars k).length_eq.symm
    rw [hk, hR, ENat.mul_top (Module.length_pos (R := k) (M := ResidueField R)).ne']

/-- The dimension over a field `k` of a module `M` of finite length over a local `k`-algebra `R`
whose residue field `κ` is finite over `k` is `[κ : k]` times the length of `M` over `R`. -/
theorem finrank_eq_finrank_residueField_mul (k R M : Type*) [Field k] [CommRing R]
    [IsLocalRing R] [Algebra k R] [AddCommGroup M] [Module R M] [Module k M]
    [IsScalarTower k R M] [Module.Finite k (ResidueField R)] :
    Module.finrank k M = Module.finrank k (ResidueField R) * (Module.length R M).toNat := by
  have h := length_eq_length_residueField_mul k R M
  rw [Module.length_eq_rank, Module.length_eq_finrank] at h
  rw [Module.finrank, ← Cardinal.toNat_toENat, h, ENat.toNat_mul, ENat.toNat_natCast]

/-- Let `R` be a local algebra over a field `k` whose residue field `κ` is finite over `k`.  A
`k`-vector space `M` which is isomorphic over `k` to an `R`-module `N`, with `k` acting on `N`
through `k → R`, has dimension `[κ : k]` times the length of `N` over `R`. -/
theorem finrank_eq_finrank_residueField_mul_of_linearEquiv {k R M N : Type*} [Field k]
    [CommRing R] [IsLocalRing R] [Algebra k R] [Module.Finite k (ResidueField R)]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module R N]
    (e : letI := Module.compHom N (algebraMap k R); M ≃ₗ[k] N) :
    Module.finrank k M = Module.finrank k (ResidueField R) * (Module.length R N).toNat := by
  let : Module k N := Module.compHom N (algebraMap k R)
  have : IsScalarTower k R N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  rw [← Module.finrank_eq_finrank_residueField_mul k R N]
  exact e.finrank_eq

/-- Let `R` be a local algebra over a field `k` whose residue field is finite over `k`.  A
`k`-vector space which is isomorphic over `k` to an `R`-module `N` of finite length, with `k`
acting on `N` through `k → R`, is finite-dimensional. -/
theorem finite_of_linearEquiv_of_length_ne_top {k R M N : Type*} [Field k]
    [CommRing R] [IsLocalRing R] [Algebra k R] [Module.Finite k (ResidueField R)]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module R N]
    (e : letI := Module.compHom N (algebraMap k R); M ≃ₗ[k] N) (hN : Module.length R N ≠ ⊤) :
    Module.Finite k M := by
  let : Module k N := Module.compHom N (algebraMap k R)
  have : IsScalarTower k R N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have h : Module.length k M ≠ ⊤ := by
    rw [e.length_eq, length_eq_length_residueField_mul k R N, Module.length_eq_finrank]
    exact WithTop.mul_ne_top (ENat.natCast_ne_top _) hN
  have := (isFiniteLength_iff_isNoetherian_isArtinian.1 (Module.length_ne_top_iff.1 h)).1
  infer_instance

end Module
