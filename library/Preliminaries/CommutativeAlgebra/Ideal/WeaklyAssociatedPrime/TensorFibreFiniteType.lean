/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/WeaklyAssociatedPrime/TensorFibreFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociated
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Functoriality

/-!
# Weakly associated primes along localizations and surjections

## Main results

* `isWeaklyAssociatedPrime_tensorProduct_iff_comap`: weak association of a prime to a tensor
  product with a module over a base ring may be checked in a localization.
* `isWeaklyAssociatedPrime_comap_iff_of_surjective`: weak association of a prime is the same over a
  quotient of the ring.

## References

* [Stacks Project, Tag 05IG](https://stacks.math.columbia.edu/tag/05IG)
* [Stacks Project, Tag 05I7](https://stacks.math.columbia.edu/tag/05I7)
* [Stacks Project, Tag 05IH](https://stacks.math.columbia.edu/tag/05IH)
-/

@[expose] public section

open TensorProduct

universe u v w t

namespace DCAG.WeaklyAssociatedPrimes

section Fibre

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]

/-- If every element of `B` becomes, after multiplication by a unit coming from `A`, the image of
an element of `A`, then contracting a weakly associated prime of a `B`-module along `A → B`
gives a weakly associated prime of the same module read over `A`. -/
theorem isWeaklyAssociatedPrime_comap_of_fractions {A B L : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [AddCommGroup L] [Module A L] [Module B L] [IsScalarTower A B L]
    (hfrac : ∀ b : B, ∃ a d : A, IsUnit (algebraMap A B d) ∧
      algebraMap A B d * b = algebraMap A B a)
    {q : Ideal B} (hq : IsWeaklyAssociatedPrime B L q) :
    IsWeaklyAssociatedPrime A L (q.comap (algebraMap A B)) := by
  obtain ⟨m, hm⟩ := hq
  have : q.IsPrime := hm.1.1
  refine ⟨m, minimalPrimes_of_radical_condition _ _ (Ideal.IsPrime.comap _) ?_ ?_⟩
  · rw [annihilator_comap (S := B)]
    exact Ideal.comap_mono hm.1.2
  · intro a ha
    obtain ⟨b, hb, n, hn⟩ := exists_mul_pow_mem_of_mem_minimalPrimes hm ha
    obtain ⟨c, d, hd, he⟩ := hfrac b
    refine ⟨c, ?_, n, ?_⟩
    · intro hc
      have hh : algebraMap A B d * b ∈ q := he.symm ▸ hc
      exact hb ((this.mem_or_mem hh).resolve_left
        (fun h ↦ this.ne_top (q.eq_top_of_isUnit_mem h hd)))
    · rw [annihilator_comap (S := B), Ideal.mem_comap,
        Submodule.mem_annihilator_span_singleton, map_mul, map_pow, ← he,
        mul_assoc, mul_smul]
      rw [Submodule.mem_annihilator_span_singleton] at hn
      rw [hn, smul_zero]

/-- Over a Noetherian ring the weakly associated primes of a module are its associated primes, the
primes that are annihilators of an element. -/
theorem isWeaklyAssociatedPrime_iff_isStrictlyAssociatedPrime {A L : Type*} [CommRing A]
    [IsNoetherianRing A] [AddCommGroup L] [Module A L] (q : Ideal A) :
    IsWeaklyAssociatedPrime A L q ↔ IsStrictlyAssociatedPrime A L q := by
  simpa only [IsWeaklyAssociatedPrime, IsStrictlyAssociatedPrime, Submodule.bot_colon',
    Submodule.span_eq, eq_comm] using
    (isAssociatedPrime_tfae_of_fg (M := L) (IsNoetherian.noetherian q)).out 3 1

end Fibre

/-- Tensoring a localization map with an arbitrary module over the base ring again gives a
localization map:  `(P ⊗[R] M)` localizes to `(N ⊗[R] M)` at the same submonoid. -/
theorem isLocalizedModule_tensorRight
    {R T S P N M : Type*} [CommRing R] [CommRing T] [CommRing S]
    [Algebra R T] [Algebra R S] [Algebra T S] [IsScalarTower R T S]
    [AddCommGroup P] [Module R P] [Module T P] [IsScalarTower R T P]
    [AddCommGroup N] [Module R N] [Module T N] [IsScalarTower R T N]
    [AddCommGroup M] [Module R M]
    (U : Submonoid T) [IsLocalization U S]
    (f : P →ₗ[T] N) [IsLocalizedModule U f] :
    IsLocalizedModule U
      (TensorProduct.AlgebraTensorModule.map f (LinearMap.id : M →ₗ[R] M)) := by
  let K := P ⊗[R] M
  let L := N ⊗[R] M
  let c : K →ₗ[T] S ⊗[T] K := TensorProduct.mk T S K 1
  let e₀ : N ≃ₗ[T] S ⊗[T] P :=
    IsLocalizedModule.linearEquiv U f (TensorProduct.mk T S P 1)
  let e : S ⊗[T] K ≃ₗ[T] L :=
    (TensorProduct.AlgebraTensorModule.assoc R T T S P M).symm.trans
      (TensorProduct.AlgebraTensorModule.congr e₀.symm (LinearEquiv.refl R M))
  have he : e.toLinearMap.comp c =
      TensorProduct.AlgebraTensorModule.map f (LinearMap.id : M →ₗ[R] M) := by
    ext p m
    exact congrArg (· ⊗ₜ[R] m)
      (IsLocalizedModule.linearEquiv_symm_apply U f (TensorProduct.mk T S P 1) p)
  rw [← he]
  exact IsLocalizedModule.of_linearEquiv U c e

/-- Weak association of a prime to a tensor product `P ⊗[R] X` is unchanged by passing to a
localization of the ring together with the corresponding localization of `P`. -/
theorem isWeaklyAssociatedPrime_tensorProduct_iff_comap
    {R A A' P P' X : Type*} [CommRing R] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R A'] [Algebra A A'] [IsScalarTower R A A']
    [AddCommGroup P] [Module R P] [Module A P] [IsScalarTower R A P]
    [AddCommGroup P'] [Module R P'] [Module A P'] [IsScalarTower R A P']
    [Module A' P'] [IsScalarTower A A' P'] [IsScalarTower R A' P']
    [AddCommGroup X] [Module R X]
    (U : Submonoid A) [IsLocalization U A']
    (f : P →ₗ[A] P') [IsLocalizedModule U f]
    (q : Ideal A') :
    IsWeaklyAssociatedPrime A' (P' ⊗[R] X) q ↔
      IsWeaklyAssociatedPrime A (P ⊗[R] X) (q.comap (algebraMap A A')) := by
  have : IsLocalizedModule U
      (TensorProduct.AlgebraTensorModule.map f (LinearMap.id : X →ₗ[R] X)) :=
    isLocalizedModule_tensorRight (S := A') U f
  exact isWeaklyAssociatedPrime_iff_comap U
    (TensorProduct.AlgebraTensorModule.map f (LinearMap.id : X →ₗ[R] X)) q

/-- Along a surjective ring map `A → B`, weak association of an ideal of `B` to a `B`-module is
weak association of its contraction to the same module read over `A`. -/
theorem isWeaklyAssociatedPrime_comap_iff_of_surjective
    {A B L : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup L] [Module A L] [Module B L] [IsScalarTower A B L]
    (hs : Function.Surjective (algebraMap A B)) (q : Ideal B) :
    IsWeaklyAssociatedPrime B L q ↔
      IsWeaklyAssociatedPrime A L (q.comap (algebraMap A B)) := by
  constructor
  · refine isWeaklyAssociatedPrime_comap_of_fractions ?_
    intro b
    obtain ⟨a, rfl⟩ := hs b
    exact ⟨a, 1, by simp, by simp⟩
  · rintro ⟨m, hm⟩
    have hcp : (q.comap (algebraMap A B)).IsPrime := hm.1.1
    have hqp : q.IsPrime := by
      have h := Ideal.map_isPrime_of_surjective hs (Ideal.ker_le_comap (K := q) (algebraMap A B))
      rwa [Ideal.map_comap_of_surjective _ hs] at h
    refine ⟨m, minimalPrimes_of_radical_condition _ _ hqp ?_ ?_⟩
    · intro b hb
      obtain ⟨a, rfl⟩ := hs b
      exact hm.1.2 ((annihilator_comap (S := B) (R := A) m).ge hb)
    · intro f hf
      obtain ⟨a, rfl⟩ := hs f
      obtain ⟨s, hsq, n, hn⟩ := exists_mul_pow_mem_of_mem_minimalPrimes hm hf
      refine ⟨algebraMap A B s, hsq, n, ?_⟩
      have := (annihilator_comap (S := B) (R := A) m).le hn
      rwa [Ideal.mem_comap, map_mul, map_pow] at this

end DCAG.WeaklyAssociatedPrimes
