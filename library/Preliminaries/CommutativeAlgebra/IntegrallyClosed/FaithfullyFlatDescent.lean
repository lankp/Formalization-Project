/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/IntegrallyClosed/FaithfullyFlatDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
import Preliminaries.Tags.EgaSgaAttribute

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

/-- Divisibility descends along a faithfully flat algebra map: if `b ∣ a` holds after the map to a
faithfully flat `A`-algebra `B`, it holds in `A`. -/
public theorem algebraMap_dvd_algebraMap_iff (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] {a b : A} :
    algebraMap A B b ∣ algebraMap A B a ↔ b ∣ a := by
  rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton,
    ← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) (Ideal.span {b}), Ideal.mem_comap,
    Ideal.map_span, Set.image_singleton]

/-- If `B` is an integrally closed domain and `A → B` is injective, then a fraction `a / b` of
`Frac(A)` which is integral over `A` becomes divisible in `B`: there `b ∣ a`. -/
private theorem algebraMap_dvd_algebraMap_of_isIntegral_mk' (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [IsDomain B] [IsIntegrallyClosed B] (hinj : Function.Injective (algebraMap A B))
    {a : A} {b : nonZeroDivisors A}
    (hx : IsIntegral A (IsLocalization.mk' (FractionRing A) a b)) :
    algebraMap A B (b : A) ∣ algebraMap A B a := by
  have : IsDomain A := hinj.isDomain _
  have hinjL : Function.Injective (algebraMap A (FractionRing B)) := by
    rw [IsScalarTower.algebraMap_eq A B (FractionRing B)]
    exact (IsFractionRing.injective B (FractionRing B)).comp hinj
  -- The induced map on fraction fields.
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

/-- If `B` is a faithfully flat `A`-algebra which is an integrally closed domain, then `A` is one
too. -/
@[ega "IV 2.1.13" "more general"]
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

/-- **Stacks 033G.** Let `R → S` be a faithfully flat ring map. If `S` is a normal ring, i.e. all
its localizations at primes are normal domains, then so is `R`. -/
@[stacks 033G "Normality is inlined as `IsDomain` plus `IsIntegrallyClosed` on \
  `Localization.AtPrime 𝔭` for every prime `𝔭`, as in item (1) of tag 030C and in tag 031S, \
  Mathlib having no predicate for a normal ring; the ring map `R → S` is an `Algebra R S` \
  instance and its faithful flatness is `Module.FaithfullyFlat R S`.",
  ega "IV 6.5.4" "(i), affine case", ega "IV 2.1.13" "special case", ega "IV 7.5.3" "(vi)"]
public theorem _root_.isDomain_and_isIntegrallyClosed_atPrime_of_faithfullyFlat {R : Type*}
    [CommRing R]
    {S : Type*} [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    (hS : ∀ (q : Ideal S) [q.IsPrime],
      IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q)) :
    ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) := by
  intro p _
  -- A prime of `S` lying over `p`, which exists since `Spec S → Spec R` is surjective.
  obtain ⟨q, hq, hlo⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := S) p
  obtain ⟨_, _⟩ := hS q
  -- `R_p → S_q` is a flat local homomorphism of local rings, hence faithfully flat.
  let _ : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    Localization.AtPrime.algebraOfLiesOver p q
  have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) :=
    Localization.isLocalHom_localRingHom _ _ _ _
  have : Module.FaithfullyFlat (Localization.AtPrime p) (Localization.AtPrime q) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact isDomain_and_isIntegrallyClosed_of_faithfullyFlat _ (Localization.AtPrime q)

end DCAG.IntegrallyClosed.FlatDescent

@[expose] public section

end
