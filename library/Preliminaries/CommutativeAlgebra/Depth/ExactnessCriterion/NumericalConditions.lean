/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Depth/ExactnessCriterion/NumericalConditions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ExteriorRank
public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ComplexRank
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RingTheory.Extension.Presentation.Submersive
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.BoundedFreeComplex
import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.TrivialIsoOfExact
import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.ReductionModNonzerodivisor
import Preliminaries.CommutativeAlgebra.Depth.Acyclicity
import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Support
public import Preliminaries.CommutativeAlgebra.Depth.Nakayama
public import Preliminaries.CommutativeAlgebra.Module.IdealSmulTop
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.CommutativeAlgebra.Depth.ExactnessCriterion.MinorsAndDepth
public import Preliminaries.CommutativeAlgebra.Depth.ExactnessCriterion.DepthZero

/-!
# The numerical conditions of the exactness criterion

The numerical conditions on a complex `0 → R^{n_{e+1}} → ⋯ → R^{n_0}` of finite free modules are,
for each `k ≤ e`:

1. the rank of `φ k` is `n_{k+1} - n_{k+2} + ⋯ ± n_{e+1}`;
2. the ideal `I(φ k)` of its minors of this size has depth at least `k + 1`.

## Main results

* `rank_eq_of_exact`, `le_depth_detIdeal_of_exact`: an exact complex satisfies both.
* `numericalMat_map_atPrime`: the conditions pass to localizations at primes.
* `ker_eq_range_of_forall_atPrime`: a complex over a ring of large enough depth that is exact at
  every non-maximal prime is exact.
-/

@[expose] public section

namespace DCAG.Depth.BuchsbaumEisenbud

open RingTheory.Sequence DCAG.DeterminantalRank

/-! ## The criterion -/

section Criterion

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/-- The numerical conditions (2)(a) and (2)(b) at the map `φ k`, in terms of
`DCAG.DeterminantalRank.exteriorRank` and `DCAG.DeterminantalRank.detIdeal`. -/
def Numerical (e : ℕ) (n : ℕ → ℕ)
    (φ : ∀ i, (Fin (n (i + 1)) → R) →ₗ[R] (Fin (n i) → R)) (k : ℕ) : Prop :=
  ((exteriorRank (LinearMap.toMatrix' (φ k)) : ℤ)
      = ∑ t ∈ Finset.range (e + 1 - k), (-1) ^ t * (n (k + 1 + t) : ℤ)) ∧
    ((k + 1 : ℕ) : ℕ∞) ≤ Module.depth R (detIdeal (LinearMap.toMatrix' (φ k))) R

/-- For `e = 0` the alternating sum at `k = 0` is the single term `n 1`. -/
private lemma sum_range_one_eq (n : ℕ → ℕ) :
    ∑ t ∈ Finset.range (0 + 1 - 0), (-1 : ℤ) ^ t * (n (0 + 1 + t) : ℤ) = (n 1 : ℤ) := by
  simp

/-- The numerical conditions hold for `0 → R^{n_1} → R^{n_0}` if and only if the map is
injective. -/
lemma numerical_zero_iff (n : ℕ → ℕ)
    (φ : ∀ i, (Fin (n (i + 1)) → R) →ₗ[R] (Fin (n i) → R)) :
    Function.Injective (φ 0) ↔ Numerical 0 n φ 0 := by
  have hmv : (LinearMap.toMatrix' (φ 0)).mulVecLin = φ 0 := Matrix.toLin'_toMatrix' (φ 0)
  have h00MX := injective_iff_rank_eq_and_contains_nonZeroDivisor (LinearMap.toMatrix' (φ 0))
  rw [hmv] at h00MX
  rw [Numerical, sum_range_one_eq, h00MX,
    show ((0 + 1 : ℕ) : ℕ∞) = 1 from by norm_num,
    one_le_depth_self_iff (detIdeal (LinearMap.toMatrix' (φ 0)))]
  exact and_congr_left' (by simp)

omit [IsLocalRing R] in
/-- Let `0 → R^{n_{e+1}} → ⋯ → R^{n_0}` be exact and let `R_𝔮` have depth `0`. Then the localization
at `𝔮` of each `φ k` has the expected rank and unit determinantal ideal. -/
private lemma rank_eq_and_minorIdeal_eq_top_localization (p : Ideal R) [p.IsPrime]
    (hdepth : IsLocalRing.maximalIdeal (Localization.AtPrime p)
      ∈ associatedPrimes (Localization.AtPrime p) (Localization.AtPrime p))
    (e : ℕ) (n : ℕ → ℕ)
    (φ : ∀ i, (Fin (n (i + 1)) → R) →ₗ[R] (Fin (n i) → R))
    (hφ : ∀ k < e, φ k ∘ₗ φ (k + 1) = 0)
    (hinj : Function.Injective (φ e))
    (hex : ∀ k < e, Function.Exact (φ (k + 1)) (φ k)) :
    ∀ k ≤ e, ((DCAG.DeterminantalRank.rank ((LinearMap.toMatrix' (φ k)).map
          (algebraMap R (Localization.AtPrime p))) : ℤ)
        = ∑ t ∈ Finset.range (e + 1 - k), (-1) ^ t * (n (k + 1 + t) : ℤ))
      ∧ DCAG.DeterminantalRank.minorIdeal ((LinearMap.toMatrix' (φ k)).map
          (algebraMap R (Localization.AtPrime p))) = ⊤ := by
  have hmv : ∀ i, (LinearMap.toMatrix' (φ i)).mulVecLin = φ i :=
    fun i ↦ Matrix.toLin'_toMatrix' (φ i)
  refine rank_eq_and_minorIdeal_eq_top_of_injective_of_exact_of_depthZero hdepth e n
    (fun i ↦ (LinearMap.toMatrix' (φ i)).map (algebraMap R (Localization.AtPrime p)))
    (fun k hk ↦ ?_) ?_ (fun k hk ↦ ?_)
  · rw [← Matrix.map_mul, ← LinearMap.toMatrix'_comp, hφ k hk]
    simp
  · exact injective_map_algebraMap_atPrime p _ (by rwa [hmv])
  · rw [← LinearMap.exact_iff]
    exact exact_map_algebraMap_atPrime p _ _
      (by simpa only [hmv] using hex k hk)

/-- If the complex is exact at `R^{n_{e+1}}, …, R^{n_1}`, the rank of `φ k` is
`n_{k+1} - n_{k+2} + ⋯ ± n_{e+1}`. -/
lemma rank_eq_of_exact (e : ℕ) (n : ℕ → ℕ)
    (φ : ∀ i, (Fin (n (i + 1)) → R) →ₗ[R] (Fin (n i) → R))
    (hφ : ∀ k < e, φ k ∘ₗ φ (k + 1) = 0)
    (hinj : Function.Injective (φ e))
    (hex : ∀ k < e, Function.Exact (φ (k + 1)) (φ k)) :
    ∀ k ≤ e, (exteriorRank (LinearMap.toMatrix' (φ k)) : ℤ)
      = ∑ t ∈ Finset.range (e + 1 - k), (-1) ^ t * (n (k + 1 + t) : ℤ) := by
  intro k hk
  rw [exteriorRank_eq_rank]
  obtain ⟨q, hq⟩ := associatedPrimes.nonempty R R
  have := hq.isPrime
  have hq0 := rank_eq_and_minorIdeal_eq_top_localization q
    (maximalIdeal_mem_associatedPrimes_atPrime hq) e n φ hφ hinj hex k hk
  have hkey : DCAG.DeterminantalRank.rank (LinearMap.toMatrix' (φ k))
      = DCAG.DeterminantalRank.rank ((LinearMap.toMatrix' (φ k)).map
        (algebraMap R (Localization.AtPrime q))) := by
    refine le_antisymm (DCAG.DeterminantalRank.rank_le _ fun r hr ↦ ?_) (rank_map_le _ _)
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨ρ, γ, hne⟩ := hr
    refine hne (eq_zero_of_forall_algebraMap_atPrime_eq_zero fun q' hq' ↦ ?_)
    have := hq'.isPrime
    rw [det_submatrix_map]
    refine DCAG.DeterminantalRank.minor_eq_zero_of_rank_lt _ ?_ ρ γ
    have h1 := (rank_eq_and_minorIdeal_eq_top_localization q'
      (maximalIdeal_mem_associatedPrimes_atPrime hq') e n φ hφ hinj hex k hk).1
    have h2 := h1.trans hq0.1.symm
    lia
  rw [hkey]
  exact hq0.1

/-- If the complex is exact at `R^{n_{e+1}}, …, R^{n_1}`, then `I(φ k)` lies in no associated prime
of `R`. -/
private lemma detIdeal_not_le_of_exact (e : ℕ) (n : ℕ → ℕ)
    (φ : ∀ i, (Fin (n (i + 1)) → R) →ₗ[R] (Fin (n i) → R))
    (hφ : ∀ k < e, φ k ∘ₗ φ (k + 1) = 0)
    (hinj : Function.Injective (φ e))
    (hex : ∀ k < e, Function.Exact (φ (k + 1)) (φ k)) :
    ∀ k ≤ e, ∀ q ∈ associatedPrimes R R, ¬ detIdeal (LinearMap.toMatrix' (φ k)) ≤ q := by
  intro k hk q hq hle
  have := hq.isPrime
  have hloc := rank_eq_and_minorIdeal_eq_top_localization q
    (maximalIdeal_mem_associatedPrimes_atPrime hq) e n φ hφ hinj hex k hk
  have hrk : DCAG.DeterminantalRank.rank ((LinearMap.toMatrix' (φ k)).map
        (algebraMap R (Localization.AtPrime q)))
      = DCAG.DeterminantalRank.rank (LinearMap.toMatrix' (φ k)) := by
    have h2 := rank_eq_of_exact e n φ hφ hinj hex k hk
    rw [exteriorRank_eq_rank] at h2
    have h1 := hloc.1
    lia
  have htop : (detIdeal (LinearMap.toMatrix' (φ k))).map
      (algebraMap R (Localization.AtPrime q)) = ⊤ := by
    rw [detIdeal_eq_minorIdeal, ← minorIdeal_map_of_rank_map_eq _ _ hrk]
    exact hloc.2
  have hle2 : (⊤ : Ideal (Localization.AtPrime q))
      ≤ IsLocalRing.maximalIdeal (Localization.AtPrime q) := by
    rw [← htop, ← IsLocalization.AtPrime.map_eq_maximalIdeal q (Localization.AtPrime q)]
    exact Ideal.map_mono hle
  exact (IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime q)).ne_top
    (top_le_iff.mp hle2)

private theorem exact_map_mk_of_nonzerodivisor_aux {R : Type*} [CommRing R] {e : ℕ} {n : ℕ → ℕ}
    {φ : ∀ i, (Fin (n (i + 1)) → R) →ₗ[R] (Fin (n i) → R)} (hinj : Function.Injective (φ (e + 1)))
    (hex : ∀ k < e + 1, Function.Exact (φ (k + 1)) (φ k))
    (hmv : ∀ (i), (LinearMap.toMatrix' (φ i)).mulVecLin = φ i)
    {A : (i : ℕ) → Matrix (Fin (n i)) (Fin (n (i + 1))) R}
    (hA : ∀ (i) (_hi : i ≤ e + 1), A i = LinearMap.toMatrix' (φ i))
    (hA₀ : ∀ (i) (_hi : e + 1 < i), A i = 0) {i : ℕ} (hi : i < e + 2) :
    ExactAtSucc n A i := by
  change LinearMap.ker (A i).mulVecLin = LinearMap.range (A (i + 1)).mulVecLin
  rw [hA i (by lia), hmv]
  rcases Nat.lt_or_ge i (e + 1) with h | h
  · rw [hA (i + 1) (by lia), hmv, ← LinearMap.exact_iff]
    exact hex i h
  · obtain rfl : i = e + 1 := by lia
    rw [hA₀ (e + 1 + 1) (by lia), Matrix.mulVecLin_zero, LinearMap.range_zero,
      LinearMap.ker_eq_bot.mpr hinj]

omit [IsNoetherianRing R] [IsLocalRing R] in
/-- Let `0 → R^{n_{e+2}} → ⋯ → R^{n_0}` be a complex that is exact except at `R^{n_0}`, and let `x`
be a nonzerodivisor. Then the reduction modulo `x` is exact except at `(R/x)^{n_1}` and
`(R/x)^{n_0}`. -/
private lemma exact_map_mk_of_nonzerodivisor (e : ℕ) (n : ℕ → ℕ)
    (φ : ∀ i, (Fin (n (i + 1)) → R) →ₗ[R] (Fin (n i) → R))
    (hφ : ∀ k < e + 1, φ k ∘ₗ φ (k + 1) = 0) (hinj : Function.Injective (φ (e + 1)))
    (hex : ∀ k < e + 1, Function.Exact (φ (k + 1)) (φ k)) {x : R} (hx : ∀ r, x * r = 0 → r = 0)
    {ψ : ∀ i, (Fin (n (i + 1 + 1)) → R ⧸ Ideal.span {x}) →ₗ[R ⧸ Ideal.span {x}]
      (Fin (n (i + 1)) → R ⧸ Ideal.span {x})}
    (hψ : ∀ i, ψ i = ((LinearMap.toMatrix' (φ (i + 1))).map
      (Ideal.Quotient.mk (Ideal.span {x}))).mulVecLin) :
    (∀ k < e, ψ k ∘ₗ ψ (k + 1) = 0) ∧ Function.Injective (ψ e) ∧
      ∀ k < e, Function.Exact (ψ (k + 1)) (ψ k) := by
  have hmv (i) : (LinearMap.toMatrix' (φ i)).mulVecLin = φ i := Matrix.toLin'_toMatrix' (φ i)
  have hmul (i) (hi : i ≤ e) : LinearMap.toMatrix' (φ i) * LinearMap.toMatrix' (φ (i + 1)) = 0 := by
    rw [← LinearMap.toMatrix'_comp, hφ i (by lia), map_zero]
  let A (i : ℕ) : Matrix (Fin (n i)) (Fin (n (i + 1))) R :=
    if i ≤ e + 1 then LinearMap.toMatrix' (φ i) else 0
  have hA (i) (hi : i ≤ e + 1) : A i = LinearMap.toMatrix' (φ i) := ite_eq_left hi
  have hA₀ (i) (hi : e + 1 < i) : A i = 0 := ite_eq_right (Nat.not_le.mpr hi)
  have hAc : IsMatrixComplex n A := fun i ↦ by
    rcases le_or_gt i e with hi | hi
    · rw [hA i (by lia), hA (i + 1) (by lia), hmul i (by lia)]
    · rw [hA₀ (i + 1) (by lia), Matrix.mul_zero]
  have hAe (i) (hi : i < e + 2) : ExactAtSucc n A i :=
    exact_map_mk_of_nonzerodivisor_aux hinj hex hmv hA hA₀ hi
  have hker (k) (hk : k < e + 1) : LinearMap.ker (ψ k) =
      LinearMap.range ((A (k + 1 + 1)).map (Ideal.Quotient.mk (Ideal.span {x}))).mulVecLin := by
    rw [hψ, ← hA (k + 1) (by lia)]
    exact exactAtSucc_quotient_of_nonzerodivisor R (e + 2) n A hAc x hx hAe (k + 1) (by lia)
      (by lia)
  refine ⟨fun k hk ↦ ?_, ?_, fun k hk ↦ ?_⟩
  · rw [hψ, hψ, ← Matrix.mulVecLin_mul, ← Matrix.map_mul, hmul (k + 1) (by lia),
      Matrix.map_zero _ (map_zero _), Matrix.mulVecLin_zero]
  · rw [← LinearMap.ker_eq_bot, hker e (by lia), hA₀ _ (by lia), Matrix.map_zero _ (map_zero _),
      Matrix.mulVecLin_zero, LinearMap.range_zero]
  · rw [LinearMap.exact_iff, hker k (by lia), hA _ (by lia), hψ]

/-- If a complex and its reduction modulo a nonzerodivisor are exact except at the last places, then
the differentials of the reduction have the ranks of the differentials of the complex. -/
private lemma rank_map_mk_eq_of_exact {e : ℕ} {n : ℕ → ℕ}
    {φ : ∀ i, (Fin (n (i + 1)) → R) →ₗ[R] (Fin (n i) → R)}
    (hφ : ∀ k < e + 1, φ k ∘ₗ φ (k + 1) = 0) (hinj : Function.Injective (φ (e + 1)))
    (hex : ∀ k < e + 1, Function.Exact (φ (k + 1)) (φ k)) {x : R}
    [IsLocalRing (R ⧸ Ideal.span {x})]
    {ψ : ∀ i, (Fin (n (i + 1 + 1)) → R ⧸ Ideal.span {x}) →ₗ[R ⧸ Ideal.span {x}]
      (Fin (n (i + 1)) → R ⧸ Ideal.span {x})}
    (hψ : ∀ k < e, ψ k ∘ₗ ψ (k + 1) = 0) (hψinj : Function.Injective (ψ e))
    (hψex : ∀ k < e, Function.Exact (ψ (k + 1)) (ψ k)) {j : ℕ} (hj : j ≤ e) :
    DCAG.DeterminantalRank.rank (LinearMap.toMatrix' (ψ j)) =
      DCAG.DeterminantalRank.rank (LinearMap.toMatrix' (φ (j + 1))) := by
  have h := rank_eq_of_exact (e + 1) n φ hφ hinj hex (j + 1) (by lia)
  have h' := rank_eq_of_exact e (fun i ↦ n (i + 1)) ψ hψ hψinj hψex j hj
  rw [exteriorRank_eq_rank] at h h'
  rw [Nat.add_sub_add_right] at h
  simp_rw [show ∀ t, j + 1 + 1 + t = j + 1 + t + 1 by lia] at h
  exact_mod_cast h'.trans h.symm

/-- If the complex is exact at `R^{n_{e+1}}, …, R^{n_1}`, then `depth_{I(φ k)}(R) ≥ k + 1` for every
`k ≤ e`. -/
private lemma le_depth_detIdeal_of_exact_aux (e : ℕ) :
    ∀ {T : Type*} [CommRing T] [IsNoetherianRing T] [IsLocalRing T] (n : ℕ → ℕ)
      (φ : ∀ i, (Fin (n (i + 1)) → T) →ₗ[T] (Fin (n i) → T)),
      (∀ k < e, φ k ∘ₗ φ (k + 1) = 0) → Function.Injective (φ e) →
      (∀ k < e, Function.Exact (φ (k + 1)) (φ k)) →
      ∀ k ≤ e, ((k + 1 : ℕ) : ℕ∞)
        ≤ Module.depth T (detIdeal (LinearMap.toMatrix' (φ k))) T := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro T _ _ _ n φ hφ hinj hex k hk
    rcases k with _ | j
    · simpa using one_le_depth_of_forall_not_le_associatedPrimes
        (detIdeal_not_le_of_exact e n φ hφ hinj hex 0 hk)
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by lia⟩
    by_cases hItop : detIdeal (LinearMap.toMatrix' (φ (j + 1))) = ⊤
    · rw [hItop, depth_top]
      exact le_top
    obtain ⟨x, hxI, hx⟩ := exists_mem_nonZeroDivisors_of_forall_not_le
      (detIdeal_not_le_of_exact (e + 1) n φ hφ hinj hex (j + 1) hk)
    have : Nontrivial (T ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
      hItop (top_le_iff.mp (htop ▸ (Ideal.span_singleton_le_iff_mem _).mpr hxI))
    have : IsLocalRing (T ⧸ Ideal.span {x}) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {x})) Ideal.Quotient.mk_surjective
    let ψ (i : ℕ) := ((LinearMap.toMatrix' (φ (i + 1))).map
      (Ideal.Quotient.mk (Ideal.span {x}))).mulVecLin
    have hψm (i) : LinearMap.toMatrix' (ψ i) = (LinearMap.toMatrix' (φ (i + 1))).map
        (Ideal.Quotient.mk (Ideal.span {x})) := LinearMap.toMatrix'_toLin' _
    obtain ⟨hψφ, hψinj, hψex⟩ := exact_map_mk_of_nonzerodivisor e n φ hφ hinj hex
      (fun _ hr ↦ (mul_left_mem_nonZeroDivisors_eq_zero_iff hx).mp hr) (ψ := ψ) fun _ ↦ rfl
    have hrk := rank_map_mk_eq_of_exact hφ hinj hex hψφ hψinj hψex (j := j) (by lia)
    have hdepth := ih e (Nat.lt_succ_self e) (fun i ↦ n (i + 1)) ψ hψφ hψinj hψex j (by lia)
    rw [detIdeal_eq_minorIdeal, hψm, minorIdeal_map_of_rank_map_eq _ _ (hψm j ▸ hrk),
      ← detIdeal_eq_minorIdeal] at hdepth
    obtain ⟨rs, hrsI, hrs, hlen⟩ := exists_length_ge_of_le_depth (c := j + 1)
      (by rw [Ideal.smul_top_eq_self]; exact map_mk_ne_top hxI hItop) hdepth
    exact (Nat.cast_le.mpr (Nat.succ_le_succ hlen)).trans
      (succ_le_depth_of_isRegular_quotient hxI hx hItop hrsI hrs)

/-- If the complex is exact at `R^{n_{e+1}}, …, R^{n_1}`, then `depth_{I(φ k)}(R) ≥ k + 1` for every
`k ≤ e`. -/
lemma le_depth_detIdeal_of_exact (e : ℕ) (n : ℕ → ℕ)
    (φ : ∀ i, (Fin (n (i + 1)) → R) →ₗ[R] (Fin (n i) → R))
    (hφ : ∀ k < e, φ k ∘ₗ φ (k + 1) = 0)
    (hinj : Function.Injective (φ e))
    (hex : ∀ k < e, Function.Exact (φ (k + 1)) (φ k)) :
    ∀ k ≤ e, ((k + 1 : ℕ) : ℕ∞)
      ≤ Module.depth R (detIdeal (LinearMap.toMatrix' (φ k))) R :=
  le_depth_detIdeal_of_exact_aux e n φ hφ hinj hex

/-! ### Ingredients of the converse direction -/

omit [IsLocalRing R] in
/-- A finite free module has depth at least that of the ring. -/
@[ega "0 16.4.5" "prof(A) ≤ prof(A^k)"]
private lemma depth_le_depth_pi_fin (I : Ideal R) (m : ℕ) :
    Module.depth R I R ≤ Module.depth R I (Fin m → R) := by
  induction m with
  | zero =>
    have : Subsingleton (Fin 0 → R) := ⟨fun a b ↦ funext fun i ↦ i.elim0⟩
    exact le_top.trans (Module.depth_eq_top_of_subsingleton I).ge
  | succ m ih =>
    rw [← Module.depth_eq_depth_of_linearEquiv I (Fin.consLinearEquiv R (fun _ : Fin (m + 1) ↦ R))]
    refine (le_min le_rfl ih).trans ?_
    exact (Module.min_depth_le_depth_of_exact I
      (f := (LinearMap.inl R R (Fin m → R))) (g := LinearMap.snd R R (Fin m → R))
      Function.Exact.inl_snd (fun a b h ↦ by simpa using congrArg Prod.fst h)
      (fun y ↦ ⟨(0, y), rfl⟩)).1

omit [IsNoetherianRing R] [IsLocalRing R] in
/-- If `n ≤ depth_I(R)`, then `n ≤ depth_{I R_𝔭}(R_𝔭)`. -/
private lemma le_depth_map_algebraMap_atPrime (I : Ideal R) (p : Ideal R) [p.IsPrime] {c : ℕ}
    (hc : (c : ℕ∞) ≤ Module.depth R I R) :
    (c : ℕ∞) ≤ Module.depth (Localization.AtPrime p)
      (I.map (algebraMap R (Localization.AtPrime p))) (Localization.AtPrime p) := by
  by_cases hIp : I ≤ p
  · have hIne : I ≠ ⊤ := fun h ↦ (‹p.IsPrime›).ne_top (top_le_iff.mp (h ▸ hIp))
    have hsm : I • (⊤ : Submodule R R) ≠ ⊤ := by rw [Ideal.smul_top_eq_self]; exact hIne
    obtain ⟨rs, hrsI, hrs, hlen⟩ := exists_length_ge_of_le_depth hsm hc
    have hreg : IsRegular (Localization.AtPrime p)
        (rs.map (algebraMap R (Localization.AtPrime p))) :=
      hrs.toIsWeaklyRegular.isRegular_of_isLocalization_of_mem _ p fun r hr ↦ hIp (hrsI r hr)
    refine le_trans (Nat.cast_le.mpr ?_)
      (Module.le_depth_of_isRegular (I := I.map (algebraMap R (Localization.AtPrime p))) ?_ hreg)
    · simpa using hlen
    · intro r hr
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
      exact Ideal.mem_map_of_mem _ (hrsI r' hr')
  · obtain ⟨x, hxI, hxp⟩ := IsConcreteLE.not_le_iff_exists.mp hIp
    have htop : I.map (algebraMap R (Localization.AtPrime p)) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hxI)
        (IsLocalization.map_units (Localization.AtPrime p) ⟨x, hxp⟩ (M := p.primeCompl))
    rw [htop, depth_top]
    exact le_top

omit [IsNoetherianRing R] [IsLocalRing R] in
/-- Condition (2)(b) at `i = 1`, read as the existence of a nonzerodivisor in `I`: the unit-ideal
branch supplies `1`, which is a nonzerodivisor. -/
private lemma exists_nonZeroDivisor_mem_of_one_le_depth {I : Ideal R}
    (h : 1 ≤ Module.depth R I R) : ∃ x ∈ nonZeroDivisors R, x ∈ I := by
  rcases (one_le_depth_self_iff I).mp h with rfl | ⟨x, hx, hxI⟩
  · exact ⟨1, one_mem _, Submodule.mem_top⟩
  · exact ⟨x, hx, hxI⟩

/-- The numerical conditions (2)(a) and (2)(b) at the `k`-th matrix of a complex of finite free
modules: `Numerical` read on the matrices of the differentials. -/
def NumericalMat (E : ℕ) (n : ℕ → ℕ)
    (A : ∀ i, Matrix (Fin (n i)) (Fin (n (i + 1))) R) (k : ℕ) : Prop :=
  ((exteriorRank (A k) : ℤ)
      = ∑ t ∈ Finset.range (E + 1 - k), (-1) ^ t * (n (k + 1 + t) : ℤ)) ∧
    ((k + 1 : ℕ) : ℕ∞) ≤ Module.depth R (detIdeal (A k)) R

omit [IsNoetherianRing R] [IsLocalRing R] in
/-- The two spellings of the numerical conditions agree by definition. -/
lemma numerical_iff_numericalMat (e : ℕ) (n : ℕ → ℕ)
    (φ : ∀ i, (Fin (n (i + 1)) → R) →ₗ[R] (Fin (n i) → R)) (k : ℕ) :
    Numerical e n φ k ↔ NumericalMat e n (fun i ↦ LinearMap.toMatrix' (φ i)) k := Iff.rfl

omit [IsNoetherianRing R] in
/-- The numerical conditions are inherited by every localization. -/
lemma numericalMat_map_atPrime (E : ℕ) (n : ℕ → ℕ)
    (A : ∀ i, Matrix (Fin (n i)) (Fin (n (i + 1))) R) (p : Ideal R) [p.IsPrime]
    (hnum : ∀ k ≤ E, NumericalMat E n A k) :
    ∀ k ≤ E,
      NumericalMat E n (fun i ↦ (A i).map (algebraMap R (Localization.AtPrime p))) k := by
  intro k hk
  obtain ⟨hrk, hdep⟩ := hnum k hk
  have hone : (1 : ℕ∞) ≤ Module.depth R (detIdeal (A k)) R :=
    le_trans (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)) hdep
  obtain ⟨x, hx, hxI⟩ := exists_nonZeroDivisor_mem_of_one_le_depth hone
  have hxmin : x ∈ DCAG.DeterminantalRank.minorIdeal (A k) := by rwa [← detIdeal_eq_minorIdeal]
  refine ⟨?_, ?_⟩
  · change ((exteriorRank ((A k).map (algebraMap R (Localization.AtPrime p))) : ℤ)) = _
    rw [exteriorRank_eq_rank, rank_map_algebraMap_atPrime_eq p _ hx hxmin,
      ← exteriorRank_eq_rank]
    exact hrk
  · change ((k + 1 : ℕ) : ℕ∞) ≤ Module.depth (Localization.AtPrime p)
      (detIdeal ((A k).map (algebraMap R (Localization.AtPrime p)))) _
    rw [detIdeal_eq_minorIdeal, minorIdeal_map_algebraMap_atPrime p _ hx hxmin,
      ← detIdeal_eq_minorIdeal]
    exact le_depth_map_algebraMap_atPrime _ p hdep

/-- Let `M` be a nonzero module such that every element is killed by something outside each
non-maximal prime. Then `M` has depth `0`. -/
@[ega "0 16.4.6" "(iii), special case"]
private lemma not_one_le_depth_of_forall_exists_smul_eq_zero
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M]
    (hsupp : ∀ (q : Ideal R) [q.IsPrime], q ≠ IsLocalRing.maximalIdeal R →
      ∀ y : M, ∃ s ∈ q.primeCompl, s • y = 0) :
    ¬ (1 : ℕ∞) ≤ Module.depth R (IsLocalRing.maximalIdeal R) M := by
  intro hdepth
  obtain ⟨rs, hrsI, hrs, hlen⟩ := exists_length_ge_of_le_depth
    (Module.maximalIdeal_smul_top_ne_top M) hdepth
  obtain ⟨x, rest, rfl⟩ : ∃ x rest, rs = x :: rest := by
    cases rs with
    | nil => simp at hlen
    | cons x rest => exact ⟨x, rest, rfl⟩
  have hxreg : IsSMulRegular M x := ((isRegular_cons_iff M x rest).mp hrs).1
  have hxm : x ∈ IsLocalRing.maximalIdeal R := hrsI x (by simp)
  obtain ⟨q, hq⟩ := associatedPrimes.nonempty R M
  obtain ⟨hqp, y, hy⟩ := Submodule.isAssociatedPrime_iff.mp hq
  have hmemq : ∀ r : R, r ∈ q ↔ r • y = 0 := by
    intro r
    rw [hy, Submodule.mem_colon_singleton, Submodule.mem_bot]
  have hyne : y ≠ 0 := fun h0 ↦
    hqp.ne_top ((Ideal.eq_top_iff_one q).mpr ((hmemq 1).mpr (by simp [h0])))
  have hqm : q = IsLocalRing.maximalIdeal R := by
    by_contra hne
    obtain ⟨s, hs, hsy⟩ := hsupp q hne y
    exact hs ((hmemq s).mpr hsy)
  have hxy : x • y = x • (0 : M) := by
    rw [smul_zero]
    exact (hmemq x).mp (hqm ▸ hxm)
  exact hyne (hxreg hxy)

/-- If a complex is not exact at a spot, but exact there after localizing at each non-maximal prime,
its homology there has depth `0`. -/
private lemma not_one_le_depth_quotient_ker_range
    {M₀ M₁ M₂ : Type*} [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [Module.Finite R M₁]
    (g₁ : M₁ →ₗ[R] M₀) (g₂ : M₂ →ₗ[R] M₁) (hg : ∀ v, g₂ v ∈ LinearMap.ker g₁)
    (hne : LinearMap.ker g₁ ≠ LinearMap.range g₂)
    (hsupp : ∀ (q : Ideal R) [q.IsPrime], q ≠ IsLocalRing.maximalIdeal R →
      ∀ y ∈ LinearMap.ker g₁, ∃ s ∈ q.primeCompl, s • y ∈ LinearMap.range g₂) :
    ¬ (1 : ℕ∞) ≤ Module.depth R (IsLocalRing.maximalIdeal R)
      (LinearMap.ker g₁ ⧸ LinearMap.range (g₂.codRestrict (LinearMap.ker g₁) hg)) := by
  have hQ : LinearMap.range (g₂.codRestrict (LinearMap.ker g₁) hg)
      = Submodule.comap (LinearMap.ker g₁).subtype (LinearMap.range g₂) :=
    LinearMap.range_codRestrict _ _ _
  have hmemQ : ∀ z : LinearMap.ker g₁,
      z ∈ LinearMap.range (g₂.codRestrict (LinearMap.ker g₁) hg) ↔
        (z : M₁) ∈ LinearMap.range g₂ := by
    intro z; rw [hQ]; exact Submodule.mem_comap
  have : Nontrivial (LinearMap.ker g₁ ⧸
      LinearMap.range (g₂.codRestrict (LinearMap.ker g₁) hg)) := by
    refine Submodule.Quotient.nontrivial_iff.mpr fun htop ↦ ?_
    refine hne (le_antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_))
    · exact (hmemQ ⟨z, hz⟩).mp (htop ▸ Submodule.mem_top)
    · obtain ⟨v, rfl⟩ := hz
      exact hg v
  refine not_one_le_depth_of_forall_exists_smul_eq_zero _ ?_
  intro q _ hqm y
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨s, hs, hsz⟩ := hsupp q hqm (z : M₁) z.2
  refine ⟨s, hs, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact (hmemQ (s • z)).mpr hsz

open CategoryTheory in
omit [IsNoetherianRing R] [IsLocalRing R] in
/-- The complex `⋯ → R^{n_1} → R^{n_0}` with the matrices `A_i`. -/
private noncomputable def matrixComplex (n : ℕ → ℕ)
    (A : ∀ i, Matrix (Fin (n i)) (Fin (n (i + 1))) R) (hA : ∀ i, A i * A (i + 1) = 0) :
    ChainComplex (ModuleCat R) ℕ :=
  ChainComplex.of (fun j ↦ ModuleCat.of R (Fin (n j) → R)) (fun j ↦ ModuleCat.ofHom (A j).mulVecLin)
    fun j ↦ ModuleCat.hom_ext <| by
      simpa using (Matrix.mulVecLin_mul (A j) (A (j + 1))).symm.trans
        (by rw [hA j, Matrix.mulVecLin_zero])

omit [IsNoetherianRing R] [IsLocalRing R] in
/-- The differentials of the complex of the matrices `A_i` are the maps of these matrices. -/
private lemma hom_d_matrixComplex (n : ℕ → ℕ) (A : ∀ i, Matrix (Fin (n i)) (Fin (n (i + 1))) R)
    (hA : ∀ i, A i * A (i + 1) = 0) (j : ℕ) :
    ((matrixComplex n A hA).d (j + 1) j).hom = (A j).mulVecLin :=
  congrArg ModuleCat.Hom.hom (ChainComplex.of_d (fun j ↦ ModuleCat.of R (Fin (n j) → R))
    (fun j ↦ ModuleCat.ofHom (A j).mulVecLin) j)

omit [IsNoetherianRing R] [IsLocalRing R] in
/-- The complex of the matrices `A_i` is exact in degree `k + 1` if and only if
`Ker A_k = Im A_{k+1}`. -/
private lemma exactAt_matrixComplex_iff (n : ℕ → ℕ)
    (A : ∀ i, Matrix (Fin (n i)) (Fin (n (i + 1))) R) (hA : ∀ i, A i * A (i + 1) = 0) (k : ℕ) :
    (matrixComplex n A hA).ExactAt (k + 1) ↔
      LinearMap.ker (A k).mulVecLin = LinearMap.range (A (k + 1)).mulVecLin := by
  rw [HomologicalComplex.exactAt_iff' _ (k + 2) (k + 1) k (by simp) (by simp),
    CategoryTheory.ShortComplex.moduleCat_exact_iff_range_eq_ker, ← hom_d_matrixComplex n A hA,
    ← hom_d_matrixComplex n A hA]
  exact eq_comm

open CategoryTheory CategoryTheory.Limits in
/-- Let `R` be a Noetherian local ring of depth at least `E + 1`, and let `A` be a complex of finite
free modules that vanishes above degree `E + 1`. If `A` is exact at every non-maximal prime, it is
exact at the spots `1, …, E + 1`. -/
lemma ker_eq_range_of_forall_atPrime (E : ℕ) (n : ℕ → ℕ)
    (A : ∀ i, Matrix (Fin (n i)) (Fin (n (i + 1))) R)
    (htop : ∀ i, E + 1 < i → n i = 0)
    (hA : ∀ i, A i * A (i + 1) = 0)
    (hdep : ((E + 1 : ℕ) : ℕ∞) ≤ Module.depth R (IsLocalRing.maximalIdeal R) R)
    (hloc : ∀ (q : Ideal R) [q.IsPrime], q ≠ IsLocalRing.maximalIdeal R →
      ∀ k ≤ E, LinearMap.ker ((A k).map (algebraMap R (Localization.AtPrime q))).mulVecLin
        = LinearMap.range ((A (k + 1)).map (algebraMap R (Localization.AtPrime q))).mulVecLin) :
    ∀ k ≤ E, LinearMap.ker (A k).mulVecLin = LinearMap.range (A (k + 1)).mulVecLin := by
  set C := matrixComplex n A hA
  have : ∀ j, Module.Finite R (C.X j) := fun j ↦
    inferInstanceAs (Module.Finite R (Fin (n j) → R))
  have hzero (j : ℕ) (hj : E + 1 < j) : IsZero (C.X j) := by
    have : IsEmpty (Fin (n j)) := Fin.isEmpty_iff.mpr (htop j hj)
    exact ModuleCat.isZero_iff_subsingleton.mpr
      (inferInstanceAs (Subsingleton (Fin (n j) → R)))
  intro k hk
  rw [← exactAt_matrixComplex_iff n A hA k]
  by_contra hne
  have hbdd : BddAbove {j : ℕ | ¬ C.ExactAt j} := ⟨E + 1, fun j hj ↦ not_lt.mp fun h ↦
    hj (HomologicalComplex.ExactAt.of_isZero (hzero j h))⟩
  obtain ⟨i, hi⟩ := hbdd.exists_isGreatest_of_nonempty ⟨k + 1, hne⟩
  have hiE : i ≤ E + 1 := not_lt.mp fun h ↦
    hi.1 (HomologicalComplex.ExactAt.of_isZero (hzero i h))
  have hik : k + 1 ≤ i := hi.2 hne
  have hhom := Module.one_le_depth_homology_of_forall_le_depth_of_isGreatest_not_exactAt
    C (E + 1) hzero (fun j hj ↦ (le_trans (by exact_mod_cast hj) hdep).trans
      (depth_le_depth_pi_fin (IsLocalRing.maximalIdeal R) (n j))) hi (by lia)
  obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by lia⟩
  rw [Module.depth_eq_depth_of_linearEquiv _ (C.homologySuccLinearEquiv t)] at hhom
  have hd := hom_d_matrixComplex n A hA
  refine not_one_le_depth_quotient_ker_range (C.d (t + 1) t).hom (C.d (t + 2) (t + 1)).hom
    (C.hom_d_mem_ker t) (fun h ↦ hi.1 ((exactAt_matrixComplex_iff n A hA t).mpr ?_)) ?_ hhom
  · rwa [hd t, hd (t + 1)] at h
  · intro q _ hqm y hy
    rw [hd t] at hy
    rw [hd (t + 1)]
    exact exists_smul_mem_range_of_ker_eq_range_map q (A t) (A (t + 1))
      (hloc q hqm t (by lia)) hy

end Criterion

end DCAG.Depth.BuchsbaumEisenbud
