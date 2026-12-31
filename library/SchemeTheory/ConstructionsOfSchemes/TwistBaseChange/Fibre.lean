/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistBaseChange/Fibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Topology
public import Preliminaries.CommutativeAlgebra.Module.Localization.Exactness
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.ENatToNat
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCompare.SectionValue
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Basic

/-!
# Twists and fractions under localization at an element of degree zero

Let `ψ : 𝒜 →+*ᵍ ℬ` be a homomorphism of nonnegatively graded rings which exhibits `B` as the
localization of `A` at an element `g` of degree zero. The comparison maps on the fibres of the
twisting sheaves are bijective, and homogeneous fractions of `ℬ` lift to homogeneous fractions of
`𝒜`.

## Main results

* `bijective_fibreMap`: if `B` is the localization of `A` at `g`, the comparison map on the fibres
  of the twisting sheaves is bijective at every pair of homogeneous primes related by `ψ`.
* `exists_mem_twistGrading_mul_pow`: every element of degree `i` in the `n`-th twist of `B` becomes,
  after multiplication by a power of `ψ g`, the image of an element of degree `i` in the `n`-th
  twist of `A`.
* `exists_fraction_lift`: let `b` have degree `K` in the `n`-th twist of `ℬ` and let `s ∈ ℬ K`.
  There are `β` of degree `K` in the `n`-th twist of `𝒜` and `c ∈ 𝒜 K` such that `ψ c` is `s` times
  a power of `ψ g` and `s * ψ β = ψ c * b`.
* `notMem_base_of_notMem`: if the prime at `y` does not contain `ψ c`, the prime at the image of `y`
  does not contain `c`.

## References

* [Stacks Project, Tag 01N3](https://stacks.math.columbia.edu/tag/01N3)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry HomogeneousIdeal TopologicalSpace CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistCompare
open DCAG.AlgebraicGeometry.ProjTwistChain DCAG.AlgebraicGeometry.RelativeProj

namespace DCAG.AlgebraicGeometry.TwistBaseChange

attribute [local instance] ProjectiveSpectrum.isPrime

universe u w w'

section Pointwise

variable {A B : Type u} {σ : Type w} {τ : Type w'}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-! ### The fibres -/

/-- If `B` is the localization of `A` at `g`, the comparison map on the fibres of the twisting
sheaves is bijective at every pair of homogeneous primes related by `ψ`. -/
theorem bijective_fibreMap (ψ : 𝒜 →+*ᵍ ℬ) (x : ProjectiveSpectrum 𝒜)
    (y : ProjectiveSpectrum ℬ) (h : x.asHomogeneousIdeal = y.asHomogeneousIdeal.comap ψ)
    (g : A) [Algebra A B] (halg : (algebraMap A B : A →+* B) = ψ.toRingHom)
    [IsLocalization.Away g B] :
    Function.Bijective (fibreMap 𝒜 ℬ ψ x y h) := by
  have hIJ : x.asHomogeneousIdeal.toIdeal =
      (y.asHomogeneousIdeal.toIdeal).comap (algebraMap A B) := by
    rw [halg]
    exact congrArg HomogeneousIdeal.toIdeal h
  have hpc : (x.asHomogeneousIdeal.toIdeal).primeCompl =
      (Ideal.comap (algebraMap A B) y.asHomogeneousIdeal.toIdeal).primeCompl :=
    Submonoid.ext fun a ↦
      show a ∉ x.asHomogeneousIdeal.toIdeal ↔
        a ∉ Ideal.comap (algebraMap A B) y.asHomogeneousIdeal.toIdeal by rw [hIJ]
  have : IsLocalization (x.asHomogeneousIdeal.toIdeal).primeCompl
      (Localization.AtPrime y.asHomogeneousIdeal.toIdeal) :=
    hpc ▸ IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Submonoid.powers g) (Localization.AtPrime y.asHomogeneousIdeal.toIdeal)
      y.asHomogeneousIdeal.toIdeal
  let e := IsLocalization.algEquiv (x.asHomogeneousIdeal.toIdeal).primeCompl
    (Localization.AtPrime x.asHomogeneousIdeal.toIdeal)
    (Localization.AtPrime y.asHomogeneousIdeal.toIdeal)
  have he : Localization.localRingHom x.asHomogeneousIdeal.toIdeal
      y.asHomogeneousIdeal.toIdeal (ψ : A →+* B)
      (congrArg HomogeneousIdeal.toIdeal h) = e.toRingHom :=
    Localization.localRingHom_unique _ _ _ _ fun a ↦ by
      refine (e.commutes a).trans ?_
      rw [IsScalarTower.algebraMap_apply A B
        (Localization.AtPrime y.asHomogeneousIdeal.toIdeal)]
      exact congrArg _ (congrArg (fun φ : A →+* B ↦ φ a) halg)
  change Function.Bijective
    (Localization.localRingHom x.asHomogeneousIdeal.toIdeal y.asHomogeneousIdeal.toIdeal
      (ψ : A →+* B) (congrArg HomogeneousIdeal.toIdeal h))
  rw [he]
  exact e.bijective

/-! ### Non-vanishing transfers -/

/-- If the prime at `y` does not contain `ψ c`, the prime at the image of `y` does not contain `c`.
-/
theorem notMem_base_of_notMem (ψ : 𝒜 →+*ᵍ ℬ) {k : ℕ} {c : A} (hc : c ∈ 𝒜 k)
    (y : (mapDomain 𝒜 ℬ ψ).toScheme)
    (h : ψ c ∉ (ambientPoint 𝒜 ℬ ψ y).asHomogeneousIdeal) :
    c ∉ (basePoint 𝒜 ℬ ψ y).asHomogeneousIdeal :=
  (notMem_mapHom_base_iff 𝒜 ℬ ψ y hc).mpr h

/-! ### Lifting a homogeneous fraction -/

/-- In a nonnegative twisted degree, a twisted homogeneous piece is a homogeneous piece of the ring.
-/
private theorem mem_twistGrading_iff_of_nonneg (ℛ : ℕ → σ) {n i : ℤ} (hi : 0 ≤ i + n) (x : A) :
    x ∈ twistGrading (S := A) ℛ n i ↔ x ∈ ℛ (i + n).toNat := by
  simp [integerGrading, hi]

/-- In a negative twisted degree, the twisted homogeneous piece is zero. -/
private theorem eq_zero_of_mem_twistGrading_of_neg (ℛ : ℕ → σ) {n i : ℤ} (hi : ¬ 0 ≤ i + n)
    {x : A} (hx : x ∈ twistGrading (S := A) ℛ n i) : x = 0 := by
  simpa [integerGrading, hi] using hx

/-- Every element of degree `i` in the `n`-th twist of `B` becomes, after multiplication by a power
of `ψ g`, the image of an element of degree `i` in the `n`-th twist of `A`. -/
theorem exists_mem_twistGrading_mul_pow (ψ : 𝒜 →+*ᵍ ℬ) {g : A} (hg : g ∈ 𝒜 0)
    [Algebra A B] (halg : (algebraMap A B : A →+* B) = ψ.toRingHom) [IsLocalization.Away g B]
    (n i : ℤ) {b : B} (hb : b ∈ twistGrading (S := B) ℬ n i) :
    ∃ (β : A) (k : ℕ), β ∈ twistGrading (S := A) 𝒜 n i ∧ ψ β = b * ψ g ^ k := by
  by_cases hi : 0 ≤ i + n
  · obtain ⟨a, k, ha, hak⟩ := exists_mem_graded_mul_pow 𝒜 ℬ ψ hg halg
      ((mem_twistGrading_iff_of_nonneg ℬ hi b).1 hb)
    exact ⟨a, k, (mem_twistGrading_iff_of_nonneg 𝒜 hi a).2 ha, hak⟩
  · have hb0 := eq_zero_of_mem_twistGrading_of_neg ℬ hi hb
    exact ⟨0, 0, zero_mem _, by rw [map_zero, hb0, zero_mul]⟩

omit [GradedRing ℬ] in
/-- Multiplication by an element of degree zero preserves the degree in a twist. -/
theorem mul_mem_twistGrading {n i : ℤ} {a x : A} (ha : a ∈ 𝒜 0)
    (hx : x ∈ twistGrading (S := A) 𝒜 n i) : a * x ∈ twistGrading (S := A) 𝒜 n i := by
  by_cases hi : 0 ≤ i + n
  · rw [mem_twistGrading_iff_of_nonneg 𝒜 hi] at hx ⊢
    simpa using SetLike.mul_mem_graded ha hx
  · rw [eq_zero_of_mem_twistGrading_of_neg 𝒜 hi hx, mul_zero]
    exact zero_mem _

/-- Let `b` have degree `K` in the `n`-th twist of `ℬ` and let `s ∈ ℬ K`. There are `β` of degree
`K` in the `n`-th twist of `𝒜` and `c ∈ 𝒜 K` such that `ψ c` is `s` times a power of `ψ g` and `s *
ψ β = ψ c * b`. -/
theorem exists_fraction_lift (ψ : 𝒜 →+*ᵍ ℬ) {g : A} (hg : g ∈ 𝒜 0) [Algebra A B]
    (halg : (algebraMap A B : A →+* B) = ψ.toRingHom) [IsLocalization.Away g B]
    (n : ℤ) (K : ℕ) {b s : B} (hb : b ∈ twistGrading (S := B) ℬ n (K : ℤ)) (hs : s ∈ ℬ K) :
    ∃ (β c : A) (m : ℕ), β ∈ twistGrading (S := A) 𝒜 n (K : ℤ) ∧ c ∈ 𝒜 K ∧
      ψ c = s * ψ g ^ m ∧ s * ψ β = ψ c * b := by
  obtain ⟨β₀, j, hβ₀, hβ₀e⟩ := exists_mem_twistGrading_mul_pow 𝒜 ℬ ψ hg halg n (K : ℤ) hb
  obtain ⟨c₀, k, hc₀, hc₀e⟩ := exists_mem_graded_mul_pow 𝒜 ℬ ψ hg halg hs
  have hgk : g ^ k ∈ 𝒜 0 := by simpa using SetLike.pow_mem_graded k hg
  have hgj : g ^ j ∈ 𝒜 0 := by simpa using SetLike.pow_mem_graded j hg
  refine ⟨g ^ k * β₀, g ^ j * c₀, j + k, mul_mem_twistGrading 𝒜 hgk hβ₀, ?_, ?_, ?_⟩
  · simpa using SetLike.mul_mem_graded hgj hc₀
  · rw [map_mul, map_pow, hc₀e, pow_add]
    ring
  · rw [map_mul, map_mul, map_pow, map_pow, hβ₀e, hc₀e]
    ring

end Pointwise

end DCAG.AlgebraicGeometry.TwistBaseChange

end
