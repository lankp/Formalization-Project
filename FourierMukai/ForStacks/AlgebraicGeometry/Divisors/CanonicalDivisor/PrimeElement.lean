/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.AlgebraicGeometry.SpecToStalk
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.Choices
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.SpecToStalk
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Units
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.WeilDivisor.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.MaximallyDominating

/-!
# Canonical divisors which are multiples of a prime element

Let `A` be a normal Noetherian domain and `f` a prime element.  If a rational section of a
dualizing complex on $\operatorname{Spec} A$ has divisor $n \operatorname{div}(f)$, then
multiplication by $f^{-n}$ gives a section with divisor $0$, and the canonical divisor on a proper
birational `Y` changes by $n \operatorname{div}(f)$.

## Main results

* `AlgebraicGeometry.exists_divisor_eq_zero_and_canonicalDivisor_eq_add`.

## References

* [Stacks Project, Tag 02RW](https://stacks.math.columbia.edu/tag/02RW)

## Tags

canonical divisor, prime element, rational section
-/

public section

open CategoryTheory TopologicalSpace IsLocalRing Order IsDiscreteValuationRing Stacks.Duality
open AlgebraicGeometry.Scheme.Hom

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {A : Type u} [CommRing A] [IsDomain A] {f : A}

/-- A prime element of a domain is a prime element of the local rings at the primes containing
it. -/
private theorem prime_toStalk (hf : Prime f) (w : PrimeSpectrum A) (hw : f ∈ w.asIdeal) :
    Prime (StructureSheaf.toStalk A w f) := by
  have hle := w.asIdeal.primeCompl_le_nonZeroDivisors
  have h0 : algebraMap A ((Spec.structureSheaf A).presheaf.stalk w) f ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective _ hle)).2 hf.ne_zero
  refine (Ideal.span_singleton_prime h0).1 ?_
  rw [← Set.image_singleton, ← Ideal.map_span]
  refine IsLocalization.isPrime_of_isPrime_disjoint w.asIdeal.primeCompl _ _
    ((Ideal.span_singleton_prime hf.ne_zero).2 hf) (Set.disjoint_left.2 fun a ha ha' ↦ ha ?_)
  exact (Ideal.span_singleton_le_iff_mem _).2 hw ha'

variable [IsNormal (Spec (CommRingCat.of A))] [IsNoetherian (Spec (CommRingCat.of A))]

open scoped Classical in
/-- The order of a prime element at a prime ideal of height one is `1` if the prime ideal contains
the element, and `0` otherwise. -/
private theorem orderAt_specToGeneric_id (hf : Prime f) {z : Spec (CommRingCat.of A)}
    (hz : coheight z = 1) : (Spec (CommRingCat.of A)).orderAt (specToGeneric (𝟙 _) f) z =
      if f ∈ z.asIdeal then 1 else 0 := by
  have := isDiscreteValuationRing_stalk_of_coheight_eq_one hz
  split_ifs with h
  · have h₁ : Prime (specToStalk (𝟙 (Spec (CommRingCat.of A))) z f) :=
      (congrArg (fun q ↦ Prime (q f)) (specToStalk_id z)).mpr (prime_toStalk hf z h)
    simpa using orderAt_specToGeneric (𝟙 _) f hz (m := 1)
      ((addVal_uniformizer h₁.irreducible).trans Nat.cast_one.symm)
  · have h₁ := (isUnit_specToStalk_iff (𝟙 (Spec (CommRingCat.of A))) z f).2 h
    simpa using orderAt_specToGeneric (𝟙 _) f hz (m := 0)
      ((addVal_eq_zero_iff.2 h₁).trans Nat.cast_zero.symm)

omit [IsNormal (Spec (CommRingCat.of A))] [IsNoetherian (Spec (CommRingCat.of A))] in
/-- A nonzero element of a domain is a nonzero rational function. -/
private theorem specToGeneric_id_ne_zero (hf : f ≠ 0) (η) :
    specToGeneric (𝟙 (Spec (CommRingCat.of A))) f η ≠ 0 := by
  refine ((isUnit_specToStalk_iff (𝟙 (Spec (CommRingCat.of A))) η.1 f).2 fun h ↦ hf ?_).ne_zero
  have h₁ : closure {(show PrimeSpectrum A from η.1)} = Set.univ := by
    have h₂ : closure {η.1} ∈ irreducibleComponents (PrimeSpectrum A) := η.2
    rwa [irreducibleComponents_eq_singleton] at h₂
  have h₂ := (PrimeSpectrum.le_iff_mem_closure (show PrimeSpectrum A from η.1) ⊥).2
    (h₁ ▸ Set.mem_univ _)
  exact h₂ h

variable {Y : Scheme.{u}} [IsNoetherian Y] [IsNormal Y]
  {ω : quasiCoherentDerivedCategory (Spec (CommRingCat.of A))}

open scoped Classical in
/-- Let `f` be a prime element of `A` and `s` a rational section of a dualizing complex on
$\operatorname{Spec} A$ with divisor $n \operatorname{div}(f)$.  There is a rational section $s_1$
with divisor $0$, and for a proper birational $h \colon Y \to \operatorname{Spec} A$ the
coefficients of the canonical divisors which `s` and $s_1$ define at a point of codimension one
differ by `n` times the valuation of `f`. -/
theorem exists_divisor_eq_zero_and_canonicalDivisor_eq_add (hf : Prime f) (n : ℤ)
    (h : Y ⟶ Spec (CommRingCat.of A)) [IsProper h] (hh : IsBirational h)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    (hs : ∀ z : Spec (CommRingCat.of A), coheight z = 1 →
      s.divisor hω z = if f ∈ z.asIdeal then n else 0) :
    ∃ s₁ : RationalSection ω.obj, s₁.divisor hω = 0 ∧
      ∀ (y : Y), coheight y = 1 → ∀
        [IsDiscreteValuationRing (Y.presheaf.stalk y)] (m : ℕ),
          addVal _ (h.specToStalk y f) = m →
            canonicalDivisor h hh hω s y = canonicalDivisor h hh hω s₁ y + n * m := by
  obtain ⟨F, hF₀⟩ := Scheme.isUnit_iff_forall_ne_zero.2 (specToGeneric_id_ne_zero hf.ne_zero)
  have hF : ∀ η, (↑(F ^ (-n)) : (Spec (CommRingCat.of A)).GenericFunctions) η ≠ 0 :=
    Scheme.isUnit_iff_forall_ne_zero.1 (F ^ (-n)).isUnit
  refine ⟨s.smul _ hF, ?_, fun y hy _ m hm ↦ ?_⟩
  · ext z
    rw [RationalSection.divisor_smul, Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
      principalCycle_apply, Scheme.orderAt_units_zpow]
    by_cases hz : coheight z = 1
    · rw [hs z hz, hF₀, orderAt_specToGeneric_id hf hz]
      split_ifs <;> simp
    · rw [Scheme.orderAt_of_coheight_ne_one _ hz,
        not_not.1 fun h' ↦ hz (s.isWeilDivisor_divisor hω h')]
      simp
  · let G := Units.map (h.genericPullback hh.isMaximallyDominating).toMonoidHom F
    have h₁ : Y.orderAt G y = m := by
      have h₂ : (G : Y.GenericFunctions) = h.specToGeneric f :=
        (congrArg _ hF₀).trans (genericPullback_specToGeneric h (𝟙 _) hh.isMaximallyDominating f)
      rw [h₂, orderAt_specToGeneric h f hy hm]
    have h₃ : h.genericPullback hh.isMaximallyDominating ↑(F ^ (-n)) = ↑(G ^ (-n)) := by
      rw [← map_zpow]
      rfl
    rw [canonicalDivisor_smul, h₃, Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
      principalCycle_apply, Scheme.orderAt_units_zpow, h₁]
    ring

end AlgebraicGeometry
