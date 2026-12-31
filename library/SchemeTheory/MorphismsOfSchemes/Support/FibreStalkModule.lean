/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Support/FibreStalkModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Preliminaries.CommutativeAlgebra.Flat.ShortExact
import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
public import Preliminaries.SheavesOnSpaces.Category.ModuleCat.Sheaf.PullbackStalkColimit
public import SchemeTheory.MorphismsOfSchemes.Support.FibreStalk
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Associated primes over a quotient ring

Let `R ⟶ S` be a surjective local homomorphism of local rings. The maximal ideal of `R` is
associated to a module over `S` if and only if the maximal ideal of `S` is.

## Main definitions

* `DCAG.FibreStalkModule.quotSMulTopModule`: the `R ⧸ I`-module structure on `M ⧸ I M`.

## Main results

* `DCAG.FibreStalkModule.isAssociatedPrimeStacks_maximalIdeal_congr`: the statement above.
* `DCAG.FibreStalkModule.map_mem_associatedPrimes_quotient`: an associated prime over `R` of a
  module over `R ⧸ I` gives one over `R ⧸ I`.

## References

* [Stacks Project, Tag 00LA](https://stacks.math.columbia.edu/tag/00LA)
* [Stacks Project, Tag 05BY](https://stacks.math.columbia.edu/tag/05BY)
-/

@[expose] public section

open CategoryTheory IsLocalRing TopologicalSpace

namespace DCAG.FibreStalkModule

section Transport

variable {R S : Type*} [CommRing R] [CommRing S] {M N : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  (π : R →+* S) (φ : M ≃+ N) (hφ : ∀ (r : R) (m : M), φ (r • m) = π r • φ m)

include hφ

/-- The annihilator of `m` is the preimage of the annihilator of `φ m`. -/
private theorem comap_colon_singleton_aux (m : M) :
    ((⊥ : Submodule S N).colon {φ m}).comap π = (⊥ : Submodule R M).colon {m} := by
  ext r
  simp only [Ideal.mem_comap, Submodule.mem_colon_singleton, Submodule.mem_bot, ← hφ,
    AddEquiv.map_eq_zero_iff]

/-- If `π` is surjective, the annihilator of `φ m` is the image of the annihilator of `m`. -/
theorem colon_singleton_map (hπ : Function.Surjective π) (m : M) :
    (⊥ : Submodule S N).colon {φ m} = ((⊥ : Submodule R M).colon {m}).map π := by
  rw [← comap_colon_singleton_aux π φ hφ m, Ideal.map_comap_of_surjective _ hπ]

/-- The annihilator of `m` is the preimage of the annihilator of `φ m`. -/
theorem colon_singleton_comap (m : M) :
    ((⊥ : Submodule S N).colon {φ m}).comap π = (⊥ : Submodule R M).colon {m} :=
  comap_colon_singleton_aux π φ hφ m

/-- Let `π : R ⟶ S` be a surjective local homomorphism and `φ : M ≃ N` semilinear. The maximal ideal
of `R` is the annihilator of an element of `M` if and only if the maximal ideal of `S` is the
annihilator of an element of `N`. -/
theorem isAssociatedPrimeStacks_maximalIdeal_congr [IsLocalRing R] [IsLocalRing S]
    [IsLocalHom π] (hπ : Function.Surjective π) :
    IsStrictlyAssociatedPrime R M (maximalIdeal R) ↔
      IsStrictlyAssociatedPrime S N (maximalIdeal S) := by
  refine ⟨fun ⟨_, m, hm⟩ ↦ ⟨(maximalIdeal.isMaximal S).isPrime, φ m, ?_⟩,
    fun ⟨_, n, hn⟩ ↦ ⟨(maximalIdeal.isMaximal R).isPrime, φ.symm n, ?_⟩⟩
  · rw [Submodule.colon_span, colon_singleton_map π φ hφ hπ m,
      ← Submodule.colon_span (R := R) (N := (⊥ : Submodule R M)), hm,
      IsLocalRing.map_maximalIdeal_of_surjective π hπ]
  · rw [Submodule.colon_span, ← colon_singleton_comap π φ hφ (φ.symm n),
      AddEquiv.apply_symm_apply, ← Submodule.colon_span (R := S) (N := (⊥ : Submodule S N)),
      hn, IsLocalRing.maximalIdeal_comap π]

end Transport

section Strict

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {p : Ideal R}

/-- Over a Noetherian ring an associated prime of `M` is the annihilator of an element. -/
theorem isAssociatedPrimeStacks_of_mem_associatedPrimes [IsNoetherianRing R]
    (h : p ∈ associatedPrimes R M) : IsStrictlyAssociatedPrime R M p := by
  obtain ⟨hprime, m, hm⟩ := Submodule.isAssociatedPrime_iff.mp h
  exact ⟨hprime, m, by rw [Submodule.colon_span]; exact hm.symm⟩

end Strict

section Reduction

variable {R : Type*} [CommRing R] (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]

/-- The ideal `I` annihilates `M ⧸ I M`. -/
theorem isTorsionBySet_quotSMulTop :
    Module.IsTorsionBySet R (M ⧸ (I • (⊤ : Submodule R M))) (I : Set R) := by
  intro z a
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective (I • (⊤ : Submodule R M)) z
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul a.2 Submodule.mem_top

/-- The `R ⧸ I`-module structure on `M ⧸ I M`. -/
@[instance_reducible]
noncomputable def quotSMulTopModule :
    Module (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M))) :=
  (isTorsionBySet_quotSMulTop I M).module

/-- The action of `R` on `M ⧸ I M` is that through `R ⧸ I`. -/
theorem isScalarTower_quotSMulTop :
    letI := quotSMulTopModule I M
    IsScalarTower R (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M))) :=
  (isTorsionBySet_quotSMulTop I M).isScalarTower

end Reduction

section QuotientBase

variable {R : Type*} [CommRing R] (I : Ideal R) {N : Type*} [AddCommGroup N]
  [Module R N] [Module (R ⧸ I) N] [IsScalarTower R (R ⧸ I) N]

/-- The annihilator over `R` of an element of an `R ⧸ I`-module is the preimage of its annihilator
over `R ⧸ I`. -/
theorem colon_singleton_comap_mk (z : N) :
    (⊥ : Submodule R N).colon {z}
      = ((⊥ : Submodule (R ⧸ I) N).colon {z}).comap (Ideal.Quotient.mk I) := by
  ext r
  rw [Ideal.mem_comap]
  simp only [Submodule.mem_colon_singleton, Submodule.mem_bot]
  rw [← IsScalarTower.algebraMap_smul (R ⧸ I) r z, Ideal.Quotient.algebraMap_eq]

/-- An associated prime over `R` of an `R ⧸ I`-module contains `I`. -/
theorem le_of_mem_associatedPrimes {p : Ideal R} (hp : p ∈ associatedPrimes R N) : I ≤ p := by
  obtain ⟨-, z, hz⟩ := hp
  intro i hi
  rw [hz]
  refine Ideal.le_radical ?_
  rw [colon_singleton_comap_mk I z, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hi]
  exact Ideal.zero_mem _

/-- The image in `R ⧸ I` of an associated prime over `R` of an `R ⧸ I`-module is an associated prime
over `R ⧸ I`. -/
theorem map_mem_associatedPrimes_quotient {p : Ideal R} (hp : p ∈ associatedPrimes R N) :
    p.map (Ideal.Quotient.mk I) ∈ associatedPrimes (R ⧸ I) N := by
  have hsurj := Ideal.Quotient.mk_surjective (I := I)
  obtain ⟨hprime, z, hz⟩ := hp
  have := hprime
  have hker : RingHom.ker (Ideal.Quotient.mk I) ≤ p := by
    rw [Ideal.mk_ker]
    exact le_of_mem_associatedPrimes I ⟨hprime, z, hz⟩
  refine ⟨Ideal.map_isPrime_of_surjective hsurj hker, z, ?_⟩
  have hcomap : p = (((⊥ : Submodule (R ⧸ I) N).colon {z}).radical).comap
      (Ideal.Quotient.mk I) := by
    rw [Ideal.comap_radical, ← colon_singleton_comap_mk I z, hz]
  rw [hcomap, Ideal.map_comap_of_surjective _ hsurj]

/-- Let `R ⧸ I` be local and Noetherian and `N` a module over it. If the maximal ideal of `R` is
associated to `N`, then it is the annihilator of an element. -/
theorem isAssociatedPrimeStacks_maximalIdeal_of_mem_associatedPrimes [IsLocalRing R]
    [IsLocalRing (R ⧸ I)] [IsNoetherianRing (R ⧸ I)]
    (h : maximalIdeal R ∈ associatedPrimes R N) :
    IsStrictlyAssociatedPrime R N (maximalIdeal R) := by
  have hsurj := Ideal.Quotient.mk_surjective (I := I)
  have hlh : IsLocalHom (Ideal.Quotient.mk I) :=
    IsLocalHom.of_surjective (Ideal.Quotient.mk I) hsurj
  have h2 := map_mem_associatedPrimes_quotient I h
  rw [IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) hsurj] at h2
  refine (isAssociatedPrimeStacks_maximalIdeal_congr (Ideal.Quotient.mk I) (AddEquiv.refl N)
    (fun r z ↦ ?_) hsurj).mpr (isAssociatedPrimeStacks_of_mem_associatedPrimes h2)
  exact (IsScalarTower.algebraMap_smul (R ⧸ I) r z).symm

end QuotientBase

end DCAG.FibreStalkModule
