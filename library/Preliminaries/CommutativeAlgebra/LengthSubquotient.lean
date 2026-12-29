/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.LinearAlgebra.Quotient.Pi
public import Mathlib.RingTheory.Length

/-!
# Length of subquotients

For submodules $N$ and $Z$ of a module $M$, the subquotient $Z / (N \cap Z)$ is the quotient of
`Z` by the preimage of `N`.  Its length is invariant under injective linear maps, and the length
of a subquotient of a finite product formed componentwise is the sum of the lengths of the
components.

## Main results

* `Module.length_subquotient_congr`: invariance under an injective linear map.
* `Module.length_pi_subquotient`: subquotients of a finite product.

## Tags

length, subquotient
-/

@[expose] public section

namespace Module

variable {R : Type*} [CommRing R]

/-- An injective linear map carrying `Z` onto `Z'` and `N` onto `N'` preserves the length of the
subquotient of `Z` by `N`. -/
theorem length_subquotient_congr {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M'] (e : M →ₗ[R] M') (he : Function.Injective e) {Z N : Submodule R M}
    {Z' N' : Submodule R M'} (hZ : Z.map e = Z') (hN : N.map e = N') :
    Module.length R (Z ⧸ N.comap Z.subtype) = Module.length R (Z' ⧸ N'.comap Z'.subtype) := by
  subst hZ hN
  refine (Submodule.Quotient.equiv _ _ (Submodule.equivMapOfInjective e he Z) ?_).length_eq
  ext y
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨⟨z, hz⟩, rfl⟩ := (Submodule.equivMapOfInjective e he Z).surjective y
    have : z = x := he hxy.symm
    exact ⟨⟨z, hz⟩, this ▸ hx, rfl⟩

/-- The submodule of a product cut out componentwise is the product of the components. -/
def piSubmoduleEquiv {ι : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (Z : ∀ i, Submodule R (M i)) : Submodule.pi Set.univ Z ≃ₗ[R] ∀ i, Z i where
  toFun x i := ⟨x.1 i, x.2 i (Set.mem_univ i)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨fun i ↦ y i, fun i _ ↦ (y i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The length of a subquotient of a finite product formed componentwise is the sum of the
lengths of the components. -/
theorem length_pi_subquotient {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] (Z N : ∀ i, Submodule R (M i)) :
    Module.length R (Submodule.pi Set.univ Z ⧸
        (Submodule.pi Set.univ N).comap (Submodule.pi Set.univ Z).subtype) =
      ∑ i, Module.length R (Z i ⧸ (N i).comap (Z i).subtype) := by
  classical
  rw [← Module.length_pi_of_fintype,
    ← (Submodule.quotientPi fun i ↦ (N i).comap (Z i).subtype).length_eq]
  refine (Submodule.Quotient.equiv _ _ (piSubmoduleEquiv Z) ?_).length_eq
  ext y
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_pi,
    Set.mem_univ, forall_true_left]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    exact hx i
  · intro hy
    exact ⟨(piSubmoduleEquiv Z).symm y, hy, (piSubmoduleEquiv Z).apply_symm_apply y⟩

/-- The subquotient of `if c then Z else ⊥` by `if c then N else ⊥` has the length of the
subquotient of `Z` by `N` if `c` holds, and length zero otherwise. -/
theorem length_ite_subquotient {M : Type*} [AddCommGroup M] [Module R M] (c : Prop)
    [h : Decidable c] (Z N : Submodule R M) :
    Module.length R (↥(if c then Z else ⊥) ⧸
        (if c then N else ⊥).comap (if c then Z else ⊥).subtype) =
      if c then Module.length R (Z ⧸ N.comap Z.subtype) else 0 := by
  rcases h with h | h
  · exact Module.length_eq_zero_iff.mpr
      (inferInstanceAs (Subsingleton ((⊥ : Submodule R M) ⧸ _)))
  · rfl

/-- Restriction of scalars along a surjective ring homomorphism does not change the length of a
subquotient. -/
theorem length_subquotient_restrictScalars (Q : Type*) {R : Type*} [CommRing Q] [CommRing R]
    [Algebra Q R] (h : Function.Surjective (algebraMap Q R)) {M : Type*} [AddCommGroup M]
    [Module R M] [Module Q M] [IsScalarTower Q R M] (Z N : Submodule R M) :
    Module.length R (Z ⧸ N.comap Z.subtype) =
      Module.length Q ((Z.restrictScalars Q) ⧸
        (N.restrictScalars Q).comap (Z.restrictScalars Q).subtype) := by
  rw [← Module.length_eq_of_surjective (S := Q) (M := Z ⧸ N.comap Z.subtype) h]
  exact (Submodule.Quotient.restrictScalarsEquiv Q (N.comap Z.subtype)).length_eq.symm

end Module
