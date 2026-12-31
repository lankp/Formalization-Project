/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/IntegrallyClosed/FaithfullyFlatDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Faithfully flat descent of normality

## Main results

* `isDomain_and_isIntegrallyClosed_atPrime_of_faithfullyFlat`: for `R → S` faithfully flat with `S`
  normal, `R` is normal.

## References

* [Stacks Project, Tag 033G](https://stacks.math.columbia.edu/tag/033G)
-/

@[expose] public section

namespace DCAG.IntegrallyClosed.FlatDescent

/-- For a faithfully flat `A`-algebra `B` and `a b : A`, `b` divides `a` in `B` if and only if it
does in `A`. -/
theorem algebraMap_dvd_algebraMap_iff (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] {a b : A} :
    algebraMap A B b ∣ algebraMap A B a ↔ b ∣ a := by
  rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton,
    ← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) (Ideal.span {b}), Ideal.mem_comap,
    Ideal.map_span, Set.image_singleton]

/-- Let `A → B` be injective with `B` an integrally closed domain. If a fraction `a / b` of `A` is
integral over `A`, then `b` divides `a` in `B`. -/
private theorem algebraMap_dvd_algebraMap_of_isIntegral_mk' (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [IsDomain B] [IsIntegrallyClosed B] (hinj : Function.Injective (algebraMap A B))
    {a : A} {b : nonZeroDivisors A}
    (hx : IsIntegral A (IsLocalization.mk' (FractionRing A) a b)) :
    algebraMap A B (b : A) ∣ algebraMap A B a := by
  have : IsDomain A := hinj.isDomain _
  have hinjL : Function.Injective (algebraMap A (FractionRing B)) := by
    rw [IsScalarTower.algebraMap_eq A B (FractionRing B)]
    exact (IsFractionRing.injective B (FractionRing B)).comp hinj
  let φ : FractionRing A →ₐ[A] FractionRing B :=
    IsFractionRing.liftAlgHom (g := Algebra.ofId A (FractionRing B)) hinjL
  obtain ⟨c, hc⟩ :=
    IsIntegrallyClosed.isIntegral_iff.mp ((hx.map φ).tower_top : IsIntegral B _)
  refine ⟨c, IsFractionRing.injective B (FractionRing B) ?_⟩
  have h := congrArg φ (IsLocalization.mk'_spec (FractionRing A) a b)
  rw [map_mul, φ.commutes, φ.commutes, ← hc] at h
  rw [map_mul, ← IsScalarTower.algebraMap_apply A B (FractionRing B),
    ← IsScalarTower.algebraMap_apply A B (FractionRing B), mul_comm]
  exact h.symm

/-- If a faithfully flat `A`-algebra is an integrally closed domain, then so is `A`. See also
[EGA, IV 2.1.13]. -/
private theorem isDomain_and_isIntegrallyClosed_of_faithfullyFlat (A B : Type*) [CommRing A]
    [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B] [IsDomain B] [IsIntegrallyClosed B] :
    IsDomain A ∧ IsIntegrallyClosed A := by
  have hinj : Function.Injective (algebraMap A B) := FaithfulSMul.algebraMap_injective A B
  refine ⟨hinj.isDomain _, (isIntegrallyClosed_iff (FractionRing A)).mpr ?_⟩
  intro x hx
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) x
  obtain ⟨r, hr⟩ := (algebraMap_dvd_algebraMap_iff A B).mp
    (algebraMap_dvd_algebraMap_of_isIntegral_mk' A B hinj hx)
  exact ⟨r, by rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, mul_comm, ← hr]⟩

/-- Let `R → S` be faithfully flat. If the localizations of `S` at all primes are integrally closed
domains, then so are those of `R`. See also [EGA, IV 6.5.4], [EGA, IV 2.1.13], [EGA, IV 7.5.3]. -/
@[stacks 033G]
theorem _root_.isDomain_and_isIntegrallyClosed_atPrime_of_faithfullyFlat {R : Type*}
    [CommRing R]
    {S : Type*} [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    (hS : ∀ (q : Ideal S) [q.IsPrime],
      IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q)) :
    ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) := by
  intro p _
  obtain ⟨q, hq, hlo⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := S) p
  obtain ⟨_, _⟩ := hS q
  let _ : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    Localization.AtPrime.algebraOfLiesOver p q
  have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) :=
    Localization.isLocalHom_localRingHom _ _ _ _
  have : Module.FaithfullyFlat (Localization.AtPrime p) (Localization.AtPrime q) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact isDomain_and_isIntegrallyClosed_of_faithfullyFlat _ (Localization.AtPrime q)

end DCAG.IntegrallyClosed.FlatDescent
