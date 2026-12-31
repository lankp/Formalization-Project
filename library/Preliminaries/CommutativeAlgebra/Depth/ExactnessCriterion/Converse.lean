/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Depth/ExactnessCriterion/Converse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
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
public import Preliminaries.CommutativeAlgebra.Depth.ExactnessCriterion.NumericalConditions

/-!
# The Buchsbaum–Eisenbud exactness criterion

## Main results

* `LinearMap.injective_and_exact_iff_forall_rank_eq_and_le_depth_minors`: a complex
  `0 → R^{n_{e+1}} → ⋯ → R^{n_0}` of finite free modules over a Noetherian local ring is exact at
  `R^{n_{e+1}}, …, R^{n_1}` if and only if each `φ k : R^{n_{k+1}} → R^{n_k}` has rank
  `n_{k+1} - n_{k+2} + ⋯ ± n_{e+1}` and the ideal of its minors of this size has depth at least
  `k + 1`.

## References

* [Stacks Project, Tag 00N1](https://stacks.math.columbia.edu/tag/00N1)
-/

@[expose] public section

namespace DCAG.Depth.BuchsbaumEisenbud

open RingTheory.Sequence DCAG.DeterminantalRank

section Criterion

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

omit [IsNoetherianRing R] [IsLocalRing R] in
/-- Reindexing the exactness equation back: the equation for the reindexed matrices gives it for
the originals, the reindexings being bijections. -/
private lemma exact_eqn_unreindex {a b c a' b' c' : ℕ}
    (Mi : Matrix (Fin a) (Fin b) R) (Mi1 : Matrix (Fin b) (Fin c) R)
    (ea : Fin a' ≃ Fin a) (eb : Fin b' ≃ Fin b) (ec : Fin c' ≃ Fin c)
    (h : LinearMap.ker (Mi.submatrix ea eb).mulVecLin
      = LinearMap.range (Mi1.submatrix eb ec).mulVecLin) :
    LinearMap.ker Mi.mulVecLin = LinearMap.range Mi1.mulVecLin := by
  have h2 : LinearMap.ker ((Mi.submatrix ea eb).submatrix ea.symm eb.symm).mulVecLin
      = LinearMap.range ((Mi1.submatrix eb ec).submatrix eb.symm ec.symm).mulVecLin :=
    BoundedFreeComplex.exact_eqn_reindex (Mi.submatrix ea eb) (Mi1.submatrix eb ec)
      ea.symm eb.symm ec.symm h
  rw [Matrix.submatrix_submatrix, Matrix.submatrix_submatrix] at h2
  simpa using h2

/-- Reindexing rows and columns by bijections preserves `exteriorRank`. -/
private lemma exteriorRank_submatrix_equiv' {S : Type*} [CommRing S] [Nontrivial S]
    {a b a' b' : ℕ} (φ : Matrix (Fin a) (Fin b) S)
    (ea : Fin a' ≃ Fin a) (eb : Fin b' ≃ Fin b) :
    exteriorRank (φ.submatrix ea eb) = exteriorRank φ := by
  rw [exteriorRank_eq_rank, exteriorRank_eq_rank, DCAG.DeterminantalRank.rank_submatrix_equiv]

/-- Reindexing rows and columns by bijections preserves `detIdeal`. -/
private lemma detIdeal_submatrix_equiv' {S : Type*} [CommRing S] [Nontrivial S]
    {a b a' b' : ℕ} (φ : Matrix (Fin a) (Fin b) S)
    (ea : Fin a' ≃ Fin a) (eb : Fin b' ≃ Fin b) :
    detIdeal (φ.submatrix ea eb) = detIdeal φ := by
  rw [detIdeal_eq_minorIdeal, detIdeal_eq_minorIdeal,
    DCAG.DeterminantalRank.minorIdeal_submatrix_equiv]

/-- If a reindexing of a matrix by bijections is injective, so is the matrix. -/
private lemma injective_of_injective_submatrix {S : Type*} [CommRing S]
    {a b a' b' : ℕ} (M : Matrix (Fin a) (Fin b) S)
    (ea : Fin a' ≃ Fin a) (eb : Fin b' ≃ Fin b)
    (h : Function.Injective (M.submatrix ea eb).mulVecLin) : Function.Injective M.mulVecLin := by
  have := ker_mulVecLin_submatrix_eq_bot _ ea.symm eb.symm h
  rw [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Equiv.self_comp_symm,
    Matrix.submatrix_id_id] at this
  rwa [← LinearMap.ker_eq_bot]

omit [IsNoetherianRing R] in
/-- Over a local ring an ideal generated by a set is the unit ideal only if the set contains a
unit. -/
private lemma exists_isUnit_of_span_eq_top {s : Set R} (h : Ideal.span s = ⊤) :
    ∃ x ∈ s, IsUnit x := by
  by_contra hc
  push Not at hc
  refine (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_le_iff.mp ?_)
  rw [← h, Ideal.span_le]
  exact fun x hx ↦ (IsLocalRing.mem_maximalIdeal x).mpr (by simpa using hc x hx)

omit [IsNoetherianRing R] in
/-- If the ideal of minors of `T` is the unit ideal and its rank is the number `m` of columns, then
some `m` distinct rows of `T` form an invertible square matrix. -/
private lemma exists_isUnit_det_submatrix {N m : ℕ} (T : Matrix (Fin N) (Fin m) R)
    (hrk : exteriorRank T = m) (hI : detIdeal T = ⊤) :
    ∃ ρ : Fin m → Fin N, Function.Injective ρ ∧ IsUnit (T.submatrix ρ id).det := by
  classical
  obtain ⟨x, hx, hux⟩ := exists_isUnit_of_span_eq_top (s := minorSet T (exteriorRank T)) hI
  obtain ⟨ρ0, γ0, rfl⟩ := hx
  set e : Fin (exteriorRank T) ≃ Fin m := finCongr hrk with he
  set ρ : Fin m → Fin N := ρ0 ∘ e.symm with hρdef
  set γ : Fin m → Fin m := γ0 ∘ e.symm with hγdef
  have hdet : (T.submatrix ρ γ).det = (T.submatrix ρ0 γ0).det := by
    have h := Matrix.det_reindex_self e (T.submatrix ρ0 γ0)
    rwa [Matrix.reindex_apply, Matrix.submatrix_submatrix] at h
  have hu : IsUnit (T.submatrix ρ γ).det := by rw [hdet]; exact hux
  have hγinj : Function.Injective γ := by
    intro i j hij
    by_contra hne
    rw [Matrix.det_zero_of_column_eq hne fun k ↦ by simp [Matrix.submatrix_apply, hij]] at hu
    exact not_isUnit_zero hu
  refine ⟨ρ, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    rw [Matrix.det_zero_of_row_eq hne (funext fun k ↦ by
      simp [Matrix.submatrix_apply, hij])] at hu
    exact not_isUnit_zero hu
  · set σ : Equiv.Perm (Fin m) := Equiv.ofBijective γ (Finite.injective_iff_bijective.mp hγinj)
      with hσ
    have hsub : T.submatrix ρ γ = (T.submatrix ρ id).submatrix id σ :=
      (T.submatrix_submatrix ρ id id σ).symm
    rw [hsub, Matrix.det_permute'] at hu
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] at hu <;>
      simpa using hu

open Classical in
private theorem exists_leftInverse_and_factorization_aux {R : Type*} [CommRing R] {N m : ℕ}
    {T : Matrix (Fin N) (Fin m) R} {ρ : Fin m → Fin N} {L : Matrix (Fin m) (Fin N) R}
    {e : Fin (N - m) ≃ { x : Fin N // x ∉ Set.range ρ }}
    (hrow : ∀ (a : Fin m) (y : Fin N), (1 - T * L : Matrix (Fin N) (Fin N) R) (ρ a) y = 0) :
    (Matrix.submatrix 1 id fun (b : Fin (N - m)) ↦
          (↑((e : Fin (N - m) → { x : Fin N // x ∉ Set.range ρ }) b) : Fin N)) *
        (1 - T * L).submatrix
          (fun (b : Fin (N - m)) ↦
            (↑((e : Fin (N - m) → { x : Fin N // x ∉ Set.range ρ }) b) : Fin N))
          id =
      1 - T * L := by
  classical
  ext x y
  rw [Matrix.mul_apply]
  by_cases hx : x ∈ Set.range ρ
  · obtain ⟨a, rfl⟩ := hx
    rw [hrow]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [Matrix.submatrix_apply, id, Matrix.one_apply_ne fun h ↦ (e b).2 ⟨a, h⟩, zero_mul]
  · rw [Finset.sum_eq_single (e.symm ⟨x, hx⟩) (fun b _ hb ↦ ?_) (by simp)]
    · simp [Matrix.one_apply]
    · rw [Matrix.submatrix_apply, id, Matrix.one_apply_ne fun h ↦
        hb (e.symm_apply_eq.2 (Subtype.ext h)).symm, zero_mul]

omit [IsNoetherianRing R] in
/-- If the ideal of minors of `T : R^m → R^N` is the unit ideal and its rank is `m`, then `T` has a
left inverse `L`, and the projection `1 - T L` factors through a free module of rank `N - m`. -/
private lemma exists_leftInverse_and_factorization {N m : ℕ} (T : Matrix (Fin N) (Fin m) R)
    (hrk : exteriorRank T = m) (hI : detIdeal T = ⊤) :
    ∃ (r : ℕ) (U : Matrix (Fin r) (Fin N) R) (V : Matrix (Fin N) (Fin r) R)
      (L : Matrix (Fin m) (Fin N) R), (r : ℤ) = N - m ∧ L * T = 1 ∧ V * U = 1 - T * L := by
  classical
  obtain ⟨ρ, hρ, hB⟩ := exists_isUnit_det_submatrix T hrk hI
  let J : Matrix (Fin m) (Fin N) R := (1 : Matrix (Fin N) (Fin N) R).submatrix ρ id
  have hJ : J * T = T.submatrix ρ id := by
    simpa [J] using Matrix.submatrix_mul_equiv (1 : Matrix _ _ R) T ρ (Equiv.refl _) id
  let L := (T.submatrix ρ id)⁻¹ * J
  let e : Fin (N - m) ≃ {x // x ∉ Set.range ρ} := (Fintype.equivFinOfCardEq <| by
    rw [Fintype.card_subtype_compl, Fintype.card_fin,
      ← Fintype.card_congr (Equiv.ofInjective ρ hρ), Fintype.card_fin]).symm
  have hrow (a : Fin m) (y : Fin N) : (1 - T * L : Matrix (Fin N) (Fin N) R) (ρ a) y = 0 := by
    have : J * (1 - T * L) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hJ, Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hB, Matrix.one_mul, sub_self]
    simpa [J, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun this a) y
  refine ⟨N - m, (1 - T * L).submatrix (fun b ↦ e b) id,
    (1 : Matrix (Fin N) (Fin N) R).submatrix id (fun b ↦ e b), L, ?_, ?_, ?_⟩
  · have := Fintype.card_le_of_injective ρ hρ
    simp only [Fintype.card_fin] at this
    lia
  · rw [Matrix.mul_assoc, hJ, Matrix.nonsing_inv_mul _ hB]
  · exact exists_leftInverse_and_factorization_aux hrow

omit [IsNoetherianRing R] [IsLocalRing R] in
/-- Let `A B = 0` and let `V U` be an endomorphism of the middle module with `A V U = A` and
`im (1 - V U) ⊆ im B`. If `U₀ A V` and `U B V₂` are exact, then so are `A` and `B`. -/
private lemma ker_eq_range_of_factorization {a b c r r₀ r₂ : ℕ} {A : Matrix (Fin a) (Fin b) R}
    {B : Matrix (Fin b) (Fin c) R} (hAB : A * B = 0) (U₀ : Matrix (Fin r₀) (Fin a) R)
    (U : Matrix (Fin r) (Fin b) R) (V : Matrix (Fin b) (Fin r) R) (V₂ : Matrix (Fin c) (Fin r₂) R)
    (hA : A * (V * U) = A) (hB : ∀ v, v - (V * U).mulVec v ∈ LinearMap.range B.mulVecLin)
    (h : LinearMap.ker (U₀ * A * V).mulVecLin = LinearMap.range (U * B * V₂).mulVecLin) :
    LinearMap.ker A.mulVecLin = LinearMap.range B.mulVecLin := by
  refine le_antisymm (fun v (hv : A.mulVec v = 0) ↦ ?_) ?_
  · obtain ⟨w, hw⟩ := h.le (show U.mulVec v ∈ _ by
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hA, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero])
    have hw : (V * U).mulVec (B.mulVec (V₂.mulVec w)) = (V * U).mulVec v := by
      simpa [Matrix.mulVec_mulVec, Matrix.mul_assoc] using congrArg V.mulVec hw
    have h₁ := hB v
    have h₂ := hB (B.mulVec (V₂.mulVec w))
    rw [← hw] at h₁
    have h₃ : B.mulVec (V₂.mulVec w) ∈ LinearMap.range B.mulVecLin := ⟨_, rfl⟩
    exact (Submodule.sub_mem_iff_left _ ((Submodule.sub_mem_iff_right _ h₃).mp h₂)).mp h₁
  · rintro _ ⟨w, rfl⟩
    simp [LinearMap.mem_ker, Matrix.mulVec_mulVec, hAB]

omit [IsNoetherianRing R] [IsLocalRing R] in
/-- A complex `A, B` whose first matrix has a left inverse is exact. -/
private lemma ker_eq_range_of_leftInverse {a b c : ℕ} {A : Matrix (Fin a) (Fin b) R}
    {B : Matrix (Fin b) (Fin c) R} {L : Matrix (Fin b) (Fin a) R} (hL : L * A = 1)
    (hAB : A * B = 0) : LinearMap.ker A.mulVecLin = LinearMap.range B.mulVecLin := by
  refine le_antisymm (fun v (hv : A.mulVec v = 0) ↦ ?_) ?_
  · rw [← Matrix.one_mulVec v, ← hL, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    exact Submodule.zero_mem _
  · rintro _ ⟨w, rfl⟩
    simp [LinearMap.mem_ker, Matrix.mulVec_mulVec, hAB]

omit [IsNoetherianRing R] in
/-- Assume that the ideal of maximal minors of `A (t + 1)` is the unit ideal and that its rank is
the number of its columns. There are matrices `U i`, `V i` with `r i` rows and columns, such that
`V i * U i = 1` for `i ≤ t`, such that `V i * U i` is the projection along the image of `A i` for
`i = t + 1`, and with `r i = 0` for `i > t + 1`. -/
private lemma exists_split_stage (t : ℕ) (n : ℕ → ℕ)
    (A : ∀ i, Matrix (Fin (n i)) (Fin (n (i + 1))) R)
    (hrk : exteriorRank (A (t + 1)) = n (t + 2)) (hI : detIdeal (A (t + 1)) = ⊤) (i : ℕ) :
    ∃ (r : ℕ) (U : Matrix (Fin r) (Fin (n i)) R) (V : Matrix (Fin (n i)) (Fin r) R),
      (i ≤ t → r = n i ∧ V * U = 1) ∧
      (i = t + 1 → (r : ℤ) = n i - n (i + 1) ∧
        ∃ L : Matrix (Fin (n (i + 1))) (Fin (n i)) R, L * A i = 1 ∧ V * U = 1 - A i * L) ∧
      (t + 1 < i → r = 0) := by
  rcases lt_trichotomy i (t + 1) with hi | rfl | hi
  · exact ⟨n i, 1, 1, fun _ ↦ ⟨rfl, one_mul 1⟩, by lia, by lia⟩
  · obtain ⟨r, U, V, L, h⟩ := exists_leftInverse_and_factorization (A (t + 1)) hrk hI
    exact ⟨r, U, V, by lia, fun _ ↦ ⟨h.1, L, h.2⟩, by lia⟩
  · exact ⟨0, 0, 0, by lia, by lia, fun _ ↦ rfl⟩

omit [IsNoetherianRing R] in
/-- Assume that the ideal of maximal minors of the top differential `A (t + 1)` is the unit ideal
and that its rank is the number of its columns. Then there is a complex `A'` of finite free modules
of top degree `t + 1` whose differentials in degrees `≤ t` have the ranks and determinantal ideals
of those of `A`, and `A` is exact at the spots `1, …, t + 2` if `A'` is exact. -/
private lemma exists_top_split (t : ℕ) (n : ℕ → ℕ)
    (A : ∀ i, Matrix (Fin (n i)) (Fin (n (i + 1))) R)
    (htop : ∀ i, t + 2 < i → n i = 0)
    (hA : ∀ i, A i * A (i + 1) = 0)
    (hrk : exteriorRank (A (t + 1)) = n (t + 2))
    (hI : detIdeal (A (t + 1)) = ⊤) :
    ∃ (n' : ℕ → ℕ) (A' : ∀ i, Matrix (Fin (n' i)) (Fin (n' (i + 1))) R),
      (∀ i ≤ t, n' i = n i) ∧
      ((n' (t + 1) : ℤ) = (n (t + 1) : ℤ) - (n (t + 2) : ℤ)) ∧
      (∀ i, t + 1 < i → n' i = 0) ∧
      (∀ i, A' i * A' (i + 1) = 0) ∧
      (∀ k ≤ t, exteriorRank (A' k) = exteriorRank (A k)) ∧
      (∀ k ≤ t, detIdeal (A' k) = detIdeal (A k)) ∧
      ((∀ k ≤ t, LinearMap.ker (A' k).mulVecLin = LinearMap.range (A' (k + 1)).mulVecLin) →
        ∀ k ≤ t + 1, LinearMap.ker (A k).mulVecLin
          = LinearMap.range (A (k + 1)).mulVecLin) := by
  choose n' U V hle hmid hhi using exists_split_stage t n A hrk hI
  obtain ⟨hnt, L, hL, hVU⟩ := hmid (t + 1) rfl
  have hAVU (k : ℕ) (hk : k ≤ t) : A k * (V (k + 1) * U (k + 1)) = A k := by
    rcases hk.lt_or_eq with hk | rfl
    · rw [(hle (k + 1) hk).2, Matrix.mul_one]
    · rw [hVU, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hA, Matrix.zero_mul, sub_zero]
  have hback (k : ℕ) (hk : k ≤ t) : V k * (U k * A k * V (k + 1)) * U (k + 1) = A k := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hAVU k hk, ← Matrix.mul_assoc,
      (hle k hk).2, Matrix.one_mul]
  refine ⟨n', fun k ↦ U k * A k * V (k + 1), fun i hi ↦ (hle i hi).1, hnt, hhi, fun i ↦ ?_,
    fun k hk ↦ ?_, fun k hk ↦ ?_, fun hE k hk ↦ ?_⟩
  · rcases le_or_gt t i with hi | hi
    · have := Fin.isEmpty_iff.2 (hhi (i + 1 + 1) (by lia))
      exact Matrix.ext fun _ b ↦ isEmptyElim b
    · beta_reduce
      rw [Matrix.mul_assoc (U (i + 1)), Matrix.mul_assoc, ← Matrix.mul_assoc (V (i + 1)),
        (hle (i + 1) hi).2, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (A i), hA,
        Matrix.zero_mul, Matrix.mul_zero]
  · rw [exteriorRank_eq_rank, exteriorRank_eq_rank, rank_eq_of_eq_mul_mul rfl (hback k hk)]
  · rw [detIdeal_eq_minorIdeal, detIdeal_eq_minorIdeal,
      minorIdeal_eq_of_eq_mul_mul rfl (hback k hk)]
  · rcases hk.lt_or_eq with hk | rfl
    · have hk : k ≤ t := Nat.lt_succ_iff.1 hk
      refine ker_eq_range_of_factorization (hA k) (U k) _ _ _ (hAVU k hk) (fun v ↦ ?_) (hE k hk)
      rcases hk.lt_or_eq with hk | rfl
      · simp [(hle (k + 1) hk).2]
      · exact ⟨L.mulVec v, by simp [hVU, Matrix.sub_mulVec, Matrix.mulVec_mulVec]⟩
    · exact ker_eq_range_of_leftInverse hL (hA (t + 1))

omit [IsNoetherianRing R] [IsLocalRing R] in
/-- Let `n'` agree with `n` in degrees `≤ t` and let `n'_{t+1} = n_{t+1} - n_{t+2}`. Then the
numerical conditions of `A` in degrees `≤ t` carry over to matrices `A'` with the same ranks and
determinantal ideals. -/
private lemma numericalMat_of_split {t : ℕ} {n n' : ℕ → ℕ}
    {A : ∀ i, Matrix (Fin (n i)) (Fin (n (i + 1))) R}
    {A' : ∀ i, Matrix (Fin (n' i)) (Fin (n' (i + 1))) R} (hle : ∀ i ≤ t, n' i = n i)
    (htop : (n' (t + 1) : ℤ) = n (t + 1) - n (t + 2)) {k : ℕ} (hk : k ≤ t)
    (hrank : exteriorRank (A' k) = exteriorRank (A k)) (hideal : detIdeal (A' k) = detIdeal (A k))
    (h : NumericalMat (t + 1) n A k) : NumericalMat t n' A' k := by
  refine ⟨?_, hideal ▸ h.2⟩
  rw [hrank, h.1, show t + 1 + 1 - k = (t - k) + 2 by lia, show t + 1 - k = (t - k) + 1 by lia,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_congr rfl fun s hs ↦ by
      rw [← hle (k + 1 + s) (by have := Finset.mem_range.mp hs; lia)],
    show k + 1 + (t - k) = t + 1 by lia, htop, show k + 1 + (t - k + 1) = t + 2 by lia]
  ring

/-- If `𝔪` has height at most `d` and `q ≠ 𝔪` is a prime, then the maximal ideal of `R_q` has height
at most `d'` for some `d' < d`. -/
private lemma exists_lt_height_maximalIdeal_atPrime_le {d : ℕ}
    (hd : (IsLocalRing.maximalIdeal R).height ≤ d) (q : Ideal R) [q.IsPrime]
    (hq : q ≠ IsLocalRing.maximalIdeal R) :
    ∃ d' < d, (IsLocalRing.maximalIdeal (Localization.AtPrime q)).height ≤ (d' : ℕ∞) := by
  have : q.FiniteHeight := Ideal.finiteHeight_of_isNoetherianRing q
  have hlt : q.height < d := (Ideal.height_strict_mono_of_isPrime
    (lt_of_le_of_ne (IsLocalRing.le_maximalIdeal (‹q.IsPrime›).ne_top) hq)).trans_le hd
  obtain ⟨d', hd'⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I := q))
  refine ⟨d', by exact_mod_cast hd' ▸ hlt, ?_⟩
  rw [hd', ← IsLocalization.height_under q.primeCompl
    (IsLocalRing.maximalIdeal (Localization.AtPrime q)), Localization.AtPrime.under_maximalIdeal]

omit [IsNoetherianRing R] [IsLocalRing R] in
/-- By the numerical conditions the rank of the top differential is the number of its columns. -/
private lemma exteriorRank_eq_of_numericalMat {E : ℕ} {n : ℕ → ℕ}
    {A : ∀ i, Matrix (Fin (n i)) (Fin (n (i + 1))) R} (h : NumericalMat E n A E) :
    exteriorRank (A E) = n (E + 1) := by
  have h := h.1
  rw [Nat.add_sub_cancel_left] at h
  simpa using h

/-- A complex `0 → R^{n₁} → R^{n₀}` that satisfies the numerical conditions is exact at `R^{n₁}`. -/
private lemma ker_eq_range_of_numericalMat_zero {n : ℕ → ℕ}
    {A : ∀ i, Matrix (Fin (n i)) (Fin (n (i + 1))) R} (hn : n 2 = 0) (h : NumericalMat 0 n A 0) :
    LinearMap.ker (A 0).mulVecLin = LinearMap.range (A 1).mulVecLin := by
  have hb : LinearMap.range (A 1).mulVecLin = ⊥ :=
    BoundedFreeComplex.range_eq_bot_of_zero_source hn (A 1)
  rw [hb, LinearMap.ker_eq_bot]
  exact (injective_iff_rank_eq_and_contains_nonZeroDivisor (A 0)).mpr
    ⟨exteriorRank_eq_of_numericalMat h,
      (one_le_depth_self_iff (detIdeal (A 0))).mp (by simpa using h.2)⟩

/-- Let the maximal ideal of `R` have height at most `h`. A complex of finite free modules that
satisfies the numerical conditions is exact. -/
private theorem ker_eq_range_of_numericalMat :
    ∀ (d E : ℕ) {S : Type*} [CommRing S] [IsNoetherianRing S] [IsLocalRing S] (n : ℕ → ℕ)
      (A : ∀ i, Matrix (Fin (n i)) (Fin (n (i + 1))) S),
      (IsLocalRing.maximalIdeal S).height ≤ (d : ℕ∞) →
      (∀ i, E + 1 < i → n i = 0) → (∀ i, A i * A (i + 1) = 0) →
      (∀ k ≤ E, NumericalMat E n A k) →
      ∀ k ≤ E, LinearMap.ker (A k).mulVecLin = LinearMap.range (A (k + 1)).mulVecLin := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d IHd =>
    intro E
    induction E with
    | zero =>
      intro S _ _ _ n A _ htop _ hnum k hk
      obtain rfl : k = 0 := Nat.le_zero.mp hk
      exact ker_eq_range_of_numericalMat_zero (htop 2 (by lia)) (hnum 0 le_rfl)
    | succ t IHE =>
      intro S _ _ _ n A hht htop hA hnum
      by_cases hItop : detIdeal (A (t + 1)) = ⊤
      · obtain ⟨n', A', hn'le, hn'top, htop', hA', hrank', hideal', htransfer⟩ :=
          exists_top_split t n A htop hA (exteriorRank_eq_of_numericalMat (hnum _ le_rfl)) hItop
        exact htransfer (IHE n' A' hht htop' hA' fun k hk ↦
          numericalMat_of_split hn'le hn'top hk (hrank' k hk) (hideal' k hk) (hnum k (by lia)))
      · have hIm : detIdeal (A (t + 1)) ≤ IsLocalRing.maximalIdeal S :=
          IsLocalRing.le_maximalIdeal hItop
        have hdep : ((t + 1 + 1 : ℕ) : ℕ∞)
            ≤ Module.depth S (IsLocalRing.maximalIdeal S) S :=
          (hnum (t + 1) le_rfl).2.trans (depth_mono_ideal hIm S)
        refine ker_eq_range_of_forall_atPrime (t + 1) n A htop hA hdep ?_
        intro q _ hqm k hkt
        obtain ⟨d', hd'lt, hheight⟩ := exists_lt_height_maximalIdeal_atPrime_le hht q hqm
        exact IHd d' hd'lt (t + 1) n
          (fun i ↦ (A i).map (algebraMap S (Localization.AtPrime q))) hheight htop
          (fun i ↦ by rw [← Matrix.map_mul, hA i, Matrix.map_zero _ (map_zero _)])
          (numericalMat_map_atPrime (t + 1) n A q hnum) k hkt

omit [IsNoetherianRing R] in
/-- The truncated complex satisfies the numerical conditions of the complex. -/
private lemma numericalMat_truncMat {E : ℕ} {n : ℕ → ℕ}
    {A : ∀ i, Matrix (Fin (n i)) (Fin (n (i + 1))) R} {k : ℕ} (hk : k ≤ E)
    (h : NumericalMat E n A k) :
    NumericalMat E (truncRank (E + 1) n) (truncMat (E + 1) n A) k := by
  rw [NumericalMat, truncMat_eq n A (by lia) (by lia), exteriorRank_submatrix_equiv',
    detIdeal_submatrix_equiv', h.1]
  refine ⟨Finset.sum_congr rfl fun s hs ↦ ?_, h.2⟩
  rw [Finset.mem_range] at hs
  rw [truncRank_of_le n (show k + 1 + s ≤ E + 1 by lia)]

/-- If the numerical conditions hold for every matrix of degree `≤ E`, the complex is injective at
the top and exact below it. -/
private lemma ker_eq_range_of_numericalMat_of_lt (E : ℕ) (n : ℕ → ℕ)
    (A : ∀ i, Matrix (Fin (n i)) (Fin (n (i + 1))) R)
    (hA : ∀ i < E, A i * A (i + 1) = 0)
    (hnum : ∀ k ≤ E, NumericalMat E n A k) :
    Function.Injective (A E).mulVecLin ∧
      ∀ k < E, LinearMap.ker (A k).mulVecLin = LinearMap.range (A (k + 1)).mulVecLin := by
  have hz : ∀ i, E + 1 < i → truncRank (E + 1) n i = 0 := fun i hi ↦ truncRank_of_lt n hi
  have hmain := ker_eq_range_of_numericalMat ((IsLocalRing.maximalIdeal R).height).toNat E
    (truncRank (E + 1) n) (truncMat (E + 1) n A)
    (by rw [ENat.natCast_toNat Ideal.height_ne_top_of_isPrime]) hz
    (truncMat_mul_truncMat_eq_zero hA) fun k hk ↦ numericalMat_truncMat hk (hnum k hk)
  refine ⟨?_, fun k hk ↦ ?_⟩
  · have hE := hmain E le_rfl
    have hb : LinearMap.range (truncMat (E + 1) n A (E + 1)).mulVecLin = ⊥ :=
      BoundedFreeComplex.range_eq_bot_of_zero_source (hz (E + 2) (by lia)) _
    rw [hb, LinearMap.ker_eq_bot] at hE
    have h1 : E ≤ E + 1 := by lia
    have h2 : E + 1 ≤ E + 1 := le_rfl
    rw [truncMat_eq n A h1 h2] at hE
    exact injective_of_injective_submatrix _ (truncEquiv n h1) (truncEquiv n h2) hE
  · have hkk := hmain k (by lia)
    rw [truncMat_eq n A (show k ≤ E + 1 by lia) (show k + 1 ≤ E + 1 by lia),
      truncMat_eq n A (show k + 1 ≤ E + 1 by lia) (show k + 1 + 1 ≤ E + 1 by lia)] at hkk
    exact exact_eqn_unreindex (A k) (A (k + 1)) _ _ _ hkk

/-- Over a local Noetherian ring, if every `φ k`, `k ≤ e + 1`, has rank the alternating sum
`n_{k+1} - n_{k+2} + ⋯ ± n_{e+2}` and `depth_{I(φ k)}(R) ≥ k + 1`, then
`0 → R^{n_{e+2}} → ⋯ → R^{n_0}` is exact at `R^{n_{e+2}}, …, R^{n_1}`. -/
private lemma exact_of_forall_succ (e : ℕ) (n : ℕ → ℕ)
    (φ : ∀ i, (Fin (n (i + 1)) → R) →ₗ[R] (Fin (n i) → R))
    (hφ : ∀ k < e + 1, φ k ∘ₗ φ (k + 1) = 0)
    (hnum : ∀ k ≤ e + 1, Numerical (e + 1) n φ k) :
    Function.Injective (φ (e + 1)) ∧ ∀ k < e + 1, Function.Exact (φ (k + 1)) (φ k) := by
  have hmv : ∀ i, (LinearMap.toMatrix' (φ i)).mulVecLin = φ i :=
    fun i ↦ Matrix.toLin'_toMatrix' (φ i)
  have hA : ∀ i < e + 1, LinearMap.toMatrix' (φ i) * LinearMap.toMatrix' (φ (i + 1)) = 0 := by
    intro i hi
    rw [← LinearMap.toMatrix'_comp, hφ i hi]
    simp
  obtain ⟨hinj, hex⟩ := ker_eq_range_of_numericalMat_of_lt (e + 1) n
    (fun i ↦ LinearMap.toMatrix' (φ i)) hA fun k hk ↦ (numerical_iff_numericalMat _ n φ k).mp
      (hnum k hk)
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [← hmv (e + 1)]
    exact hinj
  · rw [LinearMap.exact_iff, ← hmv k, ← hmv (k + 1)]
    exact hex k hk

/-- If the complex is exact at `R^{n_{e+1}}, …, R^{n_1}` then each `φ k` has the expected rank and
`I(φ k)` has depth at least `k + 1`. -/
private lemma forward_of_exact (e : ℕ) (n : ℕ → ℕ)
    (φ : ∀ i, (Fin (n (i + 1)) → R) →ₗ[R] (Fin (n i) → R))
    (hφ : ∀ k < e, φ k ∘ₗ φ (k + 1) = 0)
    (hinj : Function.Injective (φ e))
    (hex : ∀ k < e, Function.Exact (φ (k + 1)) (φ k)) :
    ∀ k ≤ e, Numerical e n φ k := fun k hk ↦
  ⟨rank_eq_of_exact e n φ hφ hinj hex k hk, le_depth_detIdeal_of_exact e n φ hφ hinj hex k hk⟩

/-- If each `φ k` has the expected rank and `I(φ k)` has depth at least `k + 1`, the complex is
exact at `R^{n_{e+1}}, …, R^{n_1}`. -/
private lemma exact_of_forall (e : ℕ) (n : ℕ → ℕ)
    (φ : ∀ i, (Fin (n (i + 1)) → R) →ₗ[R] (Fin (n i) → R))
    (hφ : ∀ k < e, φ k ∘ₗ φ (k + 1) = 0)
    (hnum : ∀ k ≤ e, Numerical e n φ k) :
    Function.Injective (φ e) ∧ ∀ k < e, Function.Exact (φ (k + 1)) (φ k) := by
  cases e with
  | zero =>
    refine ⟨(numerical_zero_iff n φ).mpr (hnum 0 le_rfl), ?_⟩
    intro k hk
    exact absurd hk (Nat.not_lt_zero k)
  | succ e' => exact exact_of_forall_succ e' n φ hφ hnum

end Criterion

/-- **Stacks 00N1** (Buchsbaum–Eisenbud criterion). A complex
`0 → R^{n_{e+1}} →[φ e] R^{n_e} → ⋯ → R^{n_1} →[φ 0] R^{n_0}` of finite free modules over a
Noetherian local ring is exact at `R^{n_{e+1}}, …, R^{n_1}` if and only if, for every `k ≤ e`, the
rank of `φ k` is `r = n_{k+1} - n_{k+2} + ⋯ ± n_{e+1}`, and the ideal of the `r × r` minors of `φ k`
is `R` or contains a regular sequence of length `k + 1`. -/
@[stacks 00N1]
theorem _root_.LinearMap.injective_and_exact_iff_forall_rank_eq_and_le_depth_minors
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (e : ℕ) (n : ℕ → ℕ)
    (φ : ∀ i, (Fin (n (i + 1)) → R) →ₗ[R] (Fin (n i) → R))
    (hφ : ∀ k < e, φ k ∘ₗ φ (k + 1) = 0) :
    (Function.Injective (φ e) ∧ ∀ k < e, Function.Exact (φ (k + 1)) (φ k)) ↔
      ∀ k ≤ e, ∃ r : ℕ,
        (r : ℤ) = ∑ t ∈ Finset.range (e + 1 - k), (-1) ^ t * (n (k + 1 + t) : ℤ) ∧
        IsGreatest {j : ℕ | exteriorPower.map j (φ k) ≠ 0} r ∧
        ((k + 1 : ℕ) : ℕ∞) ≤ Module.depth R (Ideal.span {x : R |
          ∃ (ρ : Fin r → Fin (n k)) (γ : Fin r → Fin (n (k + 1))),
            ((LinearMap.toMatrix' (φ k)).submatrix ρ γ).det = x}) R := by
  have hrewrite : ∀ k : ℕ, (∃ r : ℕ,
      (r : ℤ) = ∑ t ∈ Finset.range (e + 1 - k), (-1) ^ t * (n (k + 1 + t) : ℤ) ∧
      IsGreatest {j : ℕ | exteriorPower.map j (φ k) ≠ 0} r ∧
      ((k + 1 : ℕ) : ℕ∞) ≤ Module.depth R (Ideal.span {x : R |
        ∃ (ρ : Fin r → Fin (n k)) (γ : Fin r → Fin (n (k + 1))),
          ((LinearMap.toMatrix' (φ k)).submatrix ρ γ).det = x}) R) ↔ Numerical e n φ k :=
    fun k ↦ exists_rank_iff (φ k) _ _
  refine ⟨fun h k hk ↦ (hrewrite k).mpr (forward_of_exact e n φ hφ h.1 h.2 k hk),
    fun h ↦ exact_of_forall e n φ hφ fun k hk ↦ (hrewrite k).mp (h k hk)⟩

end DCAG.Depth.BuchsbaumEisenbud
