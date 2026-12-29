/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/WeaklyAssociatedPrime/TensorFibreFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Composition
public import Preliminaries.CommutativeAlgebra.Flat.OpenFlatLocusNoetherian
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociated
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatTensorProduct
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Functoriality
public import SchemeTheory.MorphismsOfSchemes.Flat.StalkFinitePresentationAffine

/-!
# Weakly associated primes of a flat tensor product over a finite type algebra

Let `R → A` be a ring map of finite type, let `P` be a finite `A`-module and let `q` be a prime
of `A`, lying over a prime `p` of `R`, at which `P` is flat over `R`.  For an arbitrary
`R`-module `M` this file proves

`q ∈ WeakAss_A(P ⊗_R M) ↔ (p ∈ WeakAss_R(M) and q ∈ WeakAss_A(P ⊗_R κ(p)))`,

the second clause being the fibre condition of [Stacks, Tag 05IG] written over `A`:  over a
Noetherian fibre ring `A ⊗_R κ(p)` it says exactly that some prime of the fibre ring associated
to the fibre module contracts to `q`.

The one input not proved here is [Stacks, Tag 05IG] itself, the case of a ring map of *finite
presentation* and a *finitely presented* module, which is named
`DCAG.WeaklyAssociatedPrimes.TensorFibreFormula05IG` and threaded through as a hypothesis.
Everything else is proved in the library.  Two reductions carry the tag from there to the statement
above, and they are the content of this file.

First, the module.  A finite module flat over the base at `q` need not be finitely presented —
`Module.not_forall_finitePresentation_of_finite_of_flat` is the counterexample — but by
[Stacks, Tag 05I7], available here as
`DCAG.Flatness.finitePresentation_isLocalizedModule_of_flat`, its localization at `q` is
finitely presented over `A_q`.  A finitely presented `A`-module `P'` with the same localization
then exists, and its relative flat locus is open ([Stacks, Tag 00RC]), so `P'` becomes flat over
`R` on a basic open `D(g)` around `q`.  Tag 05IG applies to `A_g` and `P'_g`, and both sides of
the equivalence depend only on the localization at `q`, so the answer transports back to `P`.

Second, the algebra.  A finite type `R`-algebra is a quotient of a polynomial algebra, which is
of finite presentation, and both sides of the equivalence are insensitive to a surjective change
of the ring: the module is unchanged and the primes correspond under contraction.

## Main results

* `DCAG.WeaklyAssociatedPrimes.isWeaklyAssociatedPrime_tensorResidueField_iff` identifies the
  fibre condition over `A` with the fibre condition over the fibre ring.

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
        (fun h => this.ne_top (q.eq_top_of_isUnit_mem h hd)))
    · rw [annihilator_comap (S := B), Ideal.mem_comap,
        Submodule.mem_annihilator_span_singleton, map_mul, map_pow, ← he,
        mul_assoc, mul_smul]
      rw [Submodule.mem_annihilator_span_singleton] at hn
      rw [hn, smul_zero]

/-- Over a Noetherian ring the weakly associated primes of a module are its associated primes in
the sense of [Stacks, Tag 00LA]. -/
theorem isWeaklyAssociatedPrime_iff_isAssociatedPrimeStacks {A L : Type*} [CommRing A]
    [IsNoetherianRing A] [AddCommGroup L] [Module A L] (q : Ideal A) :
    IsWeaklyAssociatedPrime A L q ↔ IsAssociatedPrimeStacks A L q := by
  simpa only [IsWeaklyAssociatedPrime, IsAssociatedPrimeStacks, Submodule.bot_colon',
    Submodule.span_eq, eq_comm] using
    (isAssociatedPrime_tfae_of_fg (M := L) (IsNoetherian.noetherian q)).out 3 1

end Fibre

/-- Weak association is preserved and reflected by localization:  for a prime `q` of a
localization `S` of `R`, the prime `q` is weakly associated to the localized module exactly when
its contraction is weakly associated to the original one. -/
theorem isWeaklyAssociatedPrime_iff_of_isLocalization
    {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (U : Submonoid R) [IsLocalization U S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] (f : M →ₗ[R] N) [IsLocalizedModule U f]
    (q : Ideal S) (hq : q.IsPrime) :
    IsWeaklyAssociatedPrime S N q ↔
      IsWeaklyAssociatedPrime R M (Ideal.comap (algebraMap R S) q) := by
  let e := IsLocalization.orderIsoOfPrime U S
  let p : Ideal R := Ideal.under R q
  have hp : p.IsPrime := Ideal.IsPrime.comap _
  have hpd : Disjoint (U : Set R) (p : Set R) := by
    change Disjoint (U : Set R) (Ideal.under R q : Set R)
    rw [IsLocalization.disjoint_under_iff U S]
    exact hq.ne_top
  have heq : (e ⟨q, hq⟩).1 = p := rfl
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨⟨m, s⟩, hsm⟩ := IsLocalizedModule.surj U f n
    obtain ⟨v, hv⟩ := IsLocalization.map_units S s
    have hmul : f m = (v : S) • n := by
      rw [hv, algebraMap_smul]
      exact hsm.symm
    have hann : (S ∙ f m).annihilator = (S ∙ n).annihilator := by
      rw [hmul, Submodule.span_singleton_smul_eq v.isUnit]
    have hn' : q ∈ ((S ∙ f m).annihilator).minimalPrimes := by
      rwa [hann]
    change Minimal (fun J : Ideal S => J.IsPrime ∧ (S ∙ f m).annihilator ≤ J) q at hn'
    have hAnnp : (R ∙ m).annihilator ≤ p := by
      simpa [annihilatorOfElem_semiring] using
        (annOfElem_localized_le_iff U f m q hq).mp hn'.1.2
    refine ⟨m, ?_⟩
    change Minimal (fun J : Ideal R => J.IsPrime ∧ (R ∙ m).annihilator ≤ J) p
    refine ⟨⟨hp, hAnnp⟩, ?_⟩
    intro p' hp' hp'le
    have hpd' : Disjoint (U : Set R) (p' : Set R) :=
      Set.disjoint_of_subset_right hp'le hpd
    let z' : {J : Ideal S // J.IsPrime} := e.symm ⟨p', hp'.1, hpd'⟩
    let q' : Ideal S := z'.1
    have hq' : q'.IsPrime := z'.property
    have hz' : (e z').1 = p' := by
      simp [z']
    have hporder : e z' ≤ e ⟨q, hq⟩ := Subtype.coe_le_coe.mp (by rwa [hz', heq])
    have hq'le : z' ≤ ⟨q, hq⟩ := e.le_iff_le.mp hporder
    have hAnnR' : annihilatorOfElem_semiring (R := R) m ≤
        Ideal.comap (algebraMap R S) q' := by
      change annihilatorOfElem_semiring (R := R) m ≤ (e z').1
      rw [hz']
      exact hp'.2
    have hAnnq' : (S ∙ f m).annihilator ≤ q' := by
      simpa [annihilatorOfElem_semiring] using
        (annOfElem_localized_le_iff U f m q' hq').mpr hAnnR'
    have hRorder := e.monotone (Subtype.mk_le_mk.mpr (hn'.2 ⟨hq', hAnnq'⟩ hq'le) :
      (⟨q, hq⟩ : {J : Ideal S // J.IsPrime}) ≤ z')
    simpa [heq, hz'] using (Subtype.mk_le_mk.mp hRorder : (e ⟨q, hq⟩).1 ≤ (e z').1)
  · rintro ⟨m, hm⟩
    change (R ∙ m).annihilator.IsMinimalPrime p at hm
    have hAnnq : (S ∙ f m).annihilator ≤ q := by
      simpa [annihilatorOfElem_semiring] using
        (annOfElem_localized_le_iff U f m q hq).mpr hm.le
    refine ⟨f m, ?_⟩
    change Minimal (fun J : Ideal S => J.IsPrime ∧ (S ∙ f m).annihilator ≤ J) q
    refine ⟨⟨hq, hAnnq⟩, ?_⟩
    intro q' hq' hq'le
    let z' : {J : Ideal S // J.IsPrime} := ⟨q', hq'.1⟩
    let p' : Ideal R := (e z').1
    have hp' : p'.IsPrime := (e z').property.1
    have hp'le : p' ≤ p := by
      have horder : e z' ≤ e ⟨q, hq⟩ := e.monotone hq'le
      change (e z').1 ≤ p
      rw [← heq]
      exact Subtype.mk_le_mk.mp horder
    have hAnnp' : (R ∙ m).annihilator ≤ p' := by
      have hh := (annOfElem_localized_le_iff U f m q' hq'.1).mp hq'.2
      simpa [annihilatorOfElem_semiring, p', z', e, IsLocalization.orderIsoOfPrime] using hh
    have hmin := hm.2 ⟨hp', hAnnp'⟩ hp'le
    have hRorder : e ⟨q, hq⟩ ≤ e z' := Subtype.coe_le_coe.mp (by rwa [heq])
    exact e.le_iff_le.mp hRorder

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
theorem isWeaklyAssociatedPrime_tensor_comap_iff_of_isLocalization
    {R A A' P P' X : Type*} [CommRing R] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R A'] [Algebra A A'] [IsScalarTower R A A']
    [AddCommGroup P] [Module R P] [Module A P] [IsScalarTower R A P]
    [AddCommGroup P'] [Module R P'] [Module A P'] [IsScalarTower R A P']
    [Module A' P'] [IsScalarTower A A' P'] [IsScalarTower R A' P']
    [AddCommGroup X] [Module R X]
    (U : Submonoid A) [IsLocalization U A']
    (f : P →ₗ[A] P') [IsLocalizedModule U f]
    (q : Ideal A') (hq : q.IsPrime) :
    IsWeaklyAssociatedPrime A' (P' ⊗[R] X) q ↔
      IsWeaklyAssociatedPrime A (P ⊗[R] X) (q.comap (algebraMap A A')) := by
  have : IsLocalizedModule U
      (TensorProduct.AlgebraTensorModule.map f (LinearMap.id : X →ₗ[R] X)) :=
    isLocalizedModule_tensorRight (S := A') U f
  exact isWeaklyAssociatedPrime_iff_of_isLocalization U
    (TensorProduct.AlgebraTensorModule.map f (LinearMap.id : X →ₗ[R] X)) q hq

/-- Along a surjective ring map, the submonoid generated by the image of the complement of the
contraction of a prime is the complement of that prime. -/
theorem algebraMapSubmonoid_primeCompl_comap {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (hs : Function.Surjective (algebraMap A B)) (q : Ideal B) [q.IsPrime]
    [(q.comap (algebraMap A B)).IsPrime] :
    Algebra.algebraMapSubmonoid B (q.comap (algebraMap A B)).primeCompl = q.primeCompl := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hb
    obtain ⟨a, rfl⟩ := hs b
    exact ⟨a, hb, rfl⟩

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

end
