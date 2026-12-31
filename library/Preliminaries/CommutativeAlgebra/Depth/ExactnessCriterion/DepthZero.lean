/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Depth/ExactnessCriterion/DepthZero.lean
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

/-!
# The exactness criterion over a local ring of depth zero

## Main results

* `rank_eq_and_minorIdeal_eq_top_of_injective_of_exact_of_depthZero`: an exact complex
  `0 → S^{n_{e+1}} → ⋯ → S^{n_0}` of finite free modules over a Noetherian local ring of depth `0`
  has at each `k ≤ e` rank `n_{k+1} - n_{k+2} + ⋯ ± n_{e+1}` and unit determinantal ideal.
-/

@[expose] public section

namespace DCAG.Depth.BuchsbaumEisenbud

open RingTheory.Sequence DCAG.DeterminantalRank

/-! ## Partial permutation matrices: rank and minors -/

section PartialPerm

open DCAG.DeterminantalRank

variable {R : Type*} [CommRing R] {a b c : ℕ}

open Classical in
/-- The columns of a matrix that contain the entry `1`. For a partial permutation matrix
(`IsPartialPerm`) these index the identity blocks, and there are `rank M` of them. -/
private noncomputable def pivotCols (M : Matrix (Fin a) (Fin b) R) : Finset (Fin b) :=
  Finset.univ.filter fun j ↦ ∃ i, M i j = 1

private lemma mem_pivotCols {M : Matrix (Fin a) (Fin b) R} {j : Fin b} :
    j ∈ pivotCols M ↔ ∃ i, M i j = 1 := by
  classical
  simp [pivotCols]

/-- The transpose of a partial permutation matrix is one: the three conditions are symmetric in
rows and columns. -/
private lemma isPartialPerm_transpose {M : Matrix (Fin a) (Fin b) R} (hM : IsPartialPerm M) :
    IsPartialPerm M.transpose :=
  ⟨fun i j ↦ hM.1 j i, fun i j j' h h' ↦ hM.2.2 j j' i h h',
    fun i i' j h h' ↦ hM.2.1 j i i' h h'⟩

/-- A column of a `0/1` matrix containing no `1` is zero. -/
private lemma eq_zero_of_notMem_pivotCols_of_isPartialPerm {M : Matrix (Fin a) (Fin b) R}
    (hM : IsPartialPerm M) {j : Fin b} (hj : j ∉ pivotCols M) (i : Fin a) : M i j = 0 :=
  (hM.1 i j).resolve_right fun h ↦ hj (mem_pivotCols.mpr ⟨i, h⟩)

/-- A partial permutation matrix carries an identity minor of size the number of its pivot
columns. -/
private lemma exists_submatrix_eq_one_of_isPartialPerm {M : Matrix (Fin a) (Fin b) R}
    (hM : IsPartialPerm M) :
    ∃ (ρ : Fin (pivotCols M).card → Fin a) (γ : Fin (pivotCols M).card → Fin b),
      M.submatrix ρ γ = 1 := by
  classical
  set γ : Fin (pivotCols M).card → Fin b := fun t ↦ ((pivotCols M).equivFin.symm t : Fin b)
    with hγ
  have hγinj : Function.Injective γ := fun t t' h ↦
    (pivotCols M).equivFin.symm.injective (Subtype.ext h)
  have hex : ∀ t, ∃ i, M i (γ t) = 1 := fun t ↦
    mem_pivotCols.mp ((pivotCols M).equivFin.symm t).2
  choose ρ hρ using hex
  refine ⟨ρ, γ, ?_⟩
  ext s t
  rcases eq_or_ne s t with rfl | hst
  · simpa [Matrix.one_apply_eq] using hρ s
  · have hzero : M (ρ s) (γ t) = 0 :=
      (hM.1 (ρ s) (γ t)).resolve_right fun h ↦
        hst (hγinj (hM.2.1 (ρ s) (γ s) (γ t) (hρ s) h))
    simpa [Matrix.one_apply_ne hst] using hzero

/-- The rank of a partial permutation matrix is the number of its pivot columns. -/
private lemma rank_eq_card_pivotCols [Nontrivial R] {M : Matrix (Fin a) (Fin b) R}
    (hM : IsPartialPerm M) : rank M = (pivotCols M).card := by
  classical
  obtain ⟨ρ, γ, hsub⟩ := exists_submatrix_eq_one_of_isPartialPerm hM
  refine le_antisymm (DCAG.DeterminantalRank.rank_le M fun r hr ↦ ?_)
    (DCAG.DeterminantalRank.le_rank M ⟨ρ, γ, by rw [hsub, Matrix.det_one]; exact one_ne_zero⟩)
  obtain ⟨ρ', γ', hdet⟩ := hr
  by_contra hlt
  push Not at hlt
  by_cases hinj : Function.Injective γ'
  · have hout : ∃ t, γ' t ∉ pivotCols M := by
      by_contra hall
      push Not at hall
      have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin r))) γ'
        (fun t _ ↦ hall t) hinj.injOn
      simp only [Finset.card_univ, Fintype.card_fin] at hcard
      lia
    obtain ⟨t, ht⟩ := hout
    exact hdet (Matrix.det_eq_zero_of_column_eq_zero t fun i ↦
      eq_zero_of_notMem_pivotCols_of_isPartialPerm hM ht (ρ' i))
  · obtain ⟨t, t', hval, hne⟩ := Function.not_injective_iff.mp hinj
    exact hdet (Matrix.det_zero_of_column_eq hne fun k ↦ by
      simp only [Matrix.submatrix_apply, hval])

/-- The determinantal ideal of a partial permutation matrix is the unit ideal. -/
private lemma minorIdeal_eq_top_of_isPartialPerm [Nontrivial R] {M : Matrix (Fin a) (Fin b) R}
    (hM : IsPartialPerm M) : minorIdeal M = ⊤ := by
  obtain ⟨ρ, γ, hsub⟩ := exists_submatrix_eq_one_of_isPartialPerm hM
  have hr : rank M = (pivotCols M).card := rank_eq_card_pivotCols hM
  refine Ideal.eq_top_of_isUnit_mem _ (?_ : (1 : R) ∈ minorIdeal M) isUnit_one
  refine Ideal.subset_span ⟨fun t ↦ ρ (finCongr hr t), fun t ↦ γ (finCongr hr t), ?_⟩
  have hcast : M.submatrix (fun t ↦ ρ (finCongr hr t)) (fun t ↦ γ (finCongr hr t))
      = (M.submatrix ρ γ).submatrix (finCongr hr) (finCongr hr) := rfl
  rw [hcast, Matrix.det_submatrix_equiv_self, hsub, Matrix.det_one]

/-- Transposing a matrix does not change its rank: the minors of the transpose are the
transposes of the minors. -/
private lemma rank_transpose (M : Matrix (Fin a) (Fin b) R) :
    rank M.transpose = rank M := by
  have hset : rankSet M.transpose = rankSet M := by
    ext r
    constructor
    · rintro ⟨ρ, γ, h⟩
      refine ⟨γ, ρ, fun h0 ↦ h ?_⟩
      rw [← Matrix.transpose_submatrix, Matrix.det_transpose, h0]
    · rintro ⟨ρ, γ, h⟩
      refine ⟨γ, ρ, fun h0 ↦ h ?_⟩
      rw [← Matrix.det_transpose, Matrix.transpose_submatrix, h0]
  rw [rank_eq_sSup, rank_eq_sSup, hset]

/-- If `M` and `N` are partial permutation matrices with `Ker M = Im N`, the pivot rows of `N` are
the complement of the pivot columns of `M`. -/
private lemma pivotCols_compl_eq [Nontrivial R] {M : Matrix (Fin a) (Fin b) R}
    {N : Matrix (Fin b) (Fin c) R} (hM : IsPartialPerm M) (hN : IsPartialPerm N)
    (hMN : M * N = 0) (hex : LinearMap.ker M.mulVecLin ≤ LinearMap.range N.mulVecLin) :
    pivotCols N.transpose = (pivotCols M)ᶜ := by
  classical
  ext j
  simp only [Finset.mem_compl]
  constructor
  · rintro hj hjM
    obtain ⟨k, hk⟩ := mem_pivotCols.mp hj
    obtain ⟨i, hi⟩ := mem_pivotCols.mp hjM
    have h0 : (M * N) i k = 0 := by rw [hMN, Matrix.zero_apply]
    rw [Matrix.mul_apply, Finset.sum_eq_single j (fun l _ hl ↦ by
      rw [(hM.1 i l).resolve_right fun h ↦ hl (hM.2.1 i l j h hi), zero_mul]) (by simp), hi,
      show N j k = 1 from hk, one_mul] at h0
    exact one_ne_zero h0
  · intro hj
    have hker : Pi.single j (1 : R) ∈ LinearMap.ker M.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
      exact funext (eq_zero_of_notMem_pivotCols_of_isPartialPerm hM hj)
    obtain ⟨u, hu⟩ := hex hker
    have hone : ∑ l, N j l * u l = 1 := by
      have h1 := congrFun hu j
      rw [Matrix.mulVecLin_apply] at h1
      simpa [Matrix.mulVec, dotProduct] using h1
    have hnz : ∃ l, N j l = 1 := by
      by_contra hall
      push Not at hall
      rw [Finset.sum_congr rfl (fun l _ ↦ by
        rw [(hN.1 j l).resolve_right (hall l), zero_mul])] at hone
      simp only [Finset.sum_const_zero] at hone
      exact zero_ne_one hone
    obtain ⟨l, hl⟩ := hnz
    exact mem_pivotCols.mpr ⟨l, by rw [Matrix.transpose_apply, hl]⟩

/-- If two consecutive partial permutation matrices form an exact sequence, their ranks add up to
the rank of the middle free module. -/
private lemma rank_add_rank_of_exact [Nontrivial R] {M : Matrix (Fin a) (Fin b) R}
    {N : Matrix (Fin b) (Fin c) R} (hM : IsPartialPerm M) (hN : IsPartialPerm N)
    (hMN : M * N = 0) (hex : LinearMap.ker M.mulVecLin ≤ LinearMap.range N.mulVecLin) :
    rank M + rank N = b := by
  classical
  rw [rank_eq_card_pivotCols hM, ← rank_transpose N,
    rank_eq_card_pivotCols (isPartialPerm_transpose hN), pivotCols_compl_eq hM hN hMN hex]
  simp

end PartialPerm

/-- A family of ranks satisfying the recursion `rk k + rk (k + 1) = n (k + 1)` below `e`, and
vanishing above it, is the alternating sum `n (k + 1) - n (k + 2) + ⋯ ± n (e + 1)`. -/
private lemma cast_eq_alternating_sum_of_add_eq {n rk : ℕ → ℕ} {e : ℕ}
    (hadd : ∀ k, k ≤ e → rk k + rk (k + 1) = n (k + 1)) (htop : rk (e + 1) = 0) :
    ∀ k, k ≤ e → (rk k : ℤ) = ∑ t ∈ Finset.range (e + 1 - k), (-1) ^ t * (n (k + 1 + t) : ℤ) := by
  have key : ∀ d k, k + d = e →
      (rk k : ℤ) = ∑ t ∈ Finset.range (d + 1), (-1) ^ t * (n (k + 1 + t) : ℤ) := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have hke : k = e := by lia
      subst hke
      have h := hadd k le_rfl
      rw [htop, Nat.add_zero] at h
      have hs : ∑ t ∈ Finset.range (0 + 1), (-1 : ℤ) ^ t * (n (k + 1 + t) : ℤ)
          = (n (k + 1) : ℤ) := by simp
      rw [hs]
      exact_mod_cast h
    | succ d ih =>
      intro k hk
      have h2 := ih (k + 1) (by lia)
      have h3 := hadd k (by lia)
      rw [Finset.sum_range_succ']
      have hneg : ∀ t : ℕ, (-1 : ℤ) ^ (t + 1) * (n (k + 1 + (t + 1)) : ℤ)
          = -((-1) ^ t * (n (k + 1 + 1 + t) : ℤ)) := by
        intro t
        rw [pow_succ, show k + 1 + (t + 1) = k + 1 + 1 + t by lia]
        ring
      rw [Finset.sum_congr rfl (fun t _ ↦ hneg t), Finset.sum_neg_distrib, ← h2]
      simp only [pow_zero, one_mul, Nat.add_zero]
      lia
  intro k hk
  have h := key (e - k) k (by lia)
  rwa [show e - k + 1 = e + 1 - k by lia] at h

/-! ## Localizing a complex of finite free modules -/

section Localize

variable {R : Type*} [CommRing R] {a b c : ℕ}

/-- The localization map of a finite free module, componentwise. -/
private def locPi (p : Ideal R) [p.IsPrime] (k : ℕ) :
    (Fin k → R) →ₗ[R] (Fin k → Localization.AtPrime p) :=
  LinearMap.pi fun i ↦ (Algebra.linearMap R (Localization.AtPrime p)) ∘ₗ LinearMap.proj i

private instance instIsLocalizedModuleLocPi (p : Ideal R) [p.IsPrime] (k : ℕ) :
    IsLocalizedModule p.primeCompl (locPi p k) := by
  rw [locPi]; infer_instance

private lemma locPi_apply (p : Ideal R) [p.IsPrime] {k : ℕ} (v : Fin k → R) (i : Fin k) :
    locPi p k v i = algebraMap R (Localization.AtPrime p) (v i) := rfl

/-- Applying a matrix commutes with localizing the entries and the vector. -/
private lemma mulVecLin_map_locPi (p : Ideal R) [p.IsPrime] (A : Matrix (Fin a) (Fin b) R)
    (v : Fin b → R) :
    (A.map (algebraMap R (Localization.AtPrime p))).mulVecLin (locPi p b v)
      = locPi p a (A.mulVecLin v) := by
  funext i
  simp [locPi_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum]

/-- A complex of finite free modules stays exact after localizing at a prime. -/
lemma exact_map_algebraMap_atPrime (p : Ideal R) [p.IsPrime]
    (M : Matrix (Fin a) (Fin b) R) (N : Matrix (Fin b) (Fin c) R)
    (h : Function.Exact N.mulVecLin M.mulVecLin) :
    Function.Exact (N.map (algebraMap R (Localization.AtPrime p))).mulVecLin
      (M.map (algebraMap R (Localization.AtPrime p))).mulVecLin := by
  have key : ∀ {u v : ℕ} (A : Matrix (Fin u) (Fin v) R),
      IsLocalizedModule.map p.primeCompl (locPi p v) (locPi p u) A.mulVecLin
        = (A.map (algebraMap R (Localization.AtPrime p))).mulVecLin.restrictScalars R := by
    intro u v A
    refine IsLocalizedModule.ext p.primeCompl (locPi p v)
      (fun s ↦ IsLocalizedModule.map_units (locPi p u) s) (LinearMap.ext fun x ↦ ?_)
    rw [LinearMap.comp_apply, IsLocalizedModule.map_apply]
    exact (mulVecLin_map_locPi p A x).symm
  have hmap := IsLocalizedModule.map_exact p.primeCompl (locPi p c) (locPi p b) (locPi p a)
    N.mulVecLin M.mulVecLin h
  rw [key, key] at hmap
  exact hmap

/-- The localization at a prime of an injective matrix map is injective. -/
lemma injective_map_algebraMap_atPrime (p : Ideal R) [p.IsPrime]
    (M : Matrix (Fin a) (Fin b) R) (h : Function.Injective M.mulVecLin) :
    Function.Injective (M.map (algebraMap R (Localization.AtPrime p))).mulVecLin := by
  have hz : Function.Exact (0 : Matrix (Fin b) (Fin 0) R).mulVecLin M.mulVecLin := by
    rw [LinearMap.exact_iff, LinearMap.ker_eq_bot.mpr h]
    exact (BoundedFreeComplex.range_eq_bot_of_zero_source rfl _).symm
  have hmap := exact_map_algebraMap_atPrime p M (0 : Matrix (Fin b) (Fin 0) R) hz
  rw [LinearMap.exact_iff] at hmap
  rw [← LinearMap.ker_eq_bot, hmap]
  exact BoundedFreeComplex.range_eq_bot_of_zero_source rfl _

/-- If the complex localized at `𝔭` is exact at a spot and `h` lies in the kernel there, then
`s • h` lies in the image for some `s ∉ 𝔭`. -/
lemma exists_smul_mem_range_of_ker_eq_range_map (p : Ideal R) [p.IsPrime]
    (A : Matrix (Fin a) (Fin b) R) (B : Matrix (Fin b) (Fin c) R)
    (hex : LinearMap.ker (A.map (algebraMap R (Localization.AtPrime p))).mulVecLin
      = LinearMap.range (B.map (algebraMap R (Localization.AtPrime p))).mulVecLin)
    {h : Fin b → R} (hh : A.mulVecLin h = 0) :
    ∃ s ∈ p.primeCompl, s • h ∈ LinearMap.range B.mulVecLin := by
  have hker : locPi p b h ∈ LinearMap.ker
      (A.map (algebraMap R (Localization.AtPrime p))).mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_map_locPi, hh, map_zero]
  obtain ⟨w, hw⟩ := LinearMap.mem_range.mp (hex ▸ hker)
  obtain ⟨⟨v, s⟩, hvs0⟩ := IsLocalizedModule.surj p.primeCompl (locPi p c) w
  have hvs : (s : R) • w = locPi p c v := hvs0
  have hkey : locPi p b ((s : R) • h) = locPi p b (B.mulVecLin v) :=
    calc locPi p b ((s : R) • h) = (s : R) • locPi p b h := map_smul _ _ _
      _ = (s : R) • (B.map (algebraMap R (Localization.AtPrime p))).mulVecLin w := by rw [hw]
      _ = (B.map (algebraMap R (Localization.AtPrime p))).mulVecLin ((s : R) • w) :=
          (LinearMap.map_smul_of_tower _ _ _).symm
      _ = (B.map (algebraMap R (Localization.AtPrime p))).mulVecLin (locPi p c v) := by rw [hvs]
      _ = locPi p b (B.mulVecLin v) := mulVecLin_map_locPi p B v
  obtain ⟨t, ht0⟩ := (IsLocalizedModule.eq_zero_iff p.primeCompl (locPi p b)).mp
    (by rw [map_sub, hkey, sub_self] :
      locPi p b ((s : R) • h - B.mulVecLin v) = 0)
  have ht : (t : R) • ((s : R) • h - B.mulVecLin v) = 0 := ht0
  rw [smul_sub, sub_eq_zero] at ht
  exact ⟨(t : R) * (s : R), mul_mem t.2 s.2,
    ⟨(t : R) • v, by rw [LinearMap.map_smul, ← ht, mul_smul]⟩⟩

end Localize

/-! ## An exact complex over a depth-zero local ring -/

section DepthZero

open scoped Matrix
open DCAG.DeterminantalRank BoundedFreeComplex

/-- A change of bases with matrices `P₀, P₁, P₂` carries an exact pair `M, N` to an exact pair. -/
private lemma mul_eq_zero_and_ker_le_range_of_conj {S : Type*} [CommRing S] {a b c : ℕ}
    {M : Matrix (Fin a) (Fin b) S} {N : Matrix (Fin b) (Fin c) S} {P₀ Q₀ : Matrix (Fin a) (Fin a) S}
    {P₁ Q₁ : Matrix (Fin b) (Fin b) S} {P₂ Q₂ : Matrix (Fin c) (Fin c) S} (h₀ : P₀ * Q₀ = 1)
    (h₁ : P₁ * Q₁ = 1) (h₁' : Q₁ * P₁ = 1) (h₂ : P₂ * Q₂ = 1) (hMN : M * N = 0) :
    Q₀ * M * P₁ * (Q₁ * N * P₂) = 0 ∧
      (LinearMap.ker M.mulVecLin ≤ LinearMap.range N.mulVecLin →
        LinearMap.ker (Q₀ * M * P₁).mulVecLin ≤ LinearMap.range (Q₁ * N * P₂).mulVecLin) := by
  refine ⟨?_, fun h v hv ↦ ?_⟩
  · rw [Matrix.mul_assoc (Q₀ * M), ← Matrix.mul_assoc P₁, ← Matrix.mul_assoc P₁, h₁,
      Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Q₀, hMN, Matrix.mul_zero,
      Matrix.zero_mul]
  · have hker : M *ᵥ (P₁ *ᵥ v) = 0 := by
      have h2 := congrArg (P₀ *ᵥ ·) (show (Q₀ * M * P₁) *ᵥ v = 0 from hv)
      simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h₀, Matrix.one_mul,
        Matrix.mulVec_zero] using h2
    obtain ⟨w, hw⟩ := h hker
    refine ⟨Q₂ *ᵥ w, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc _ P₂, h₂, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, show N *ᵥ w = P₁ *ᵥ v from hw, Matrix.mulVec_mulVec, h₁',
      Matrix.one_mulVec]

/-- Over a Noetherian local ring whose maximal ideal is an associated prime, the differentials of an
exact complex of finite free modules are partial permutation matrices `ψ i` after a change of bases
with matrices `P i`. -/
private lemma exists_isPartialPerm_of_exact {S : Type*} [CommRing S] [IsNoetherianRing S]
    [IsLocalRing S] (hdepth : IsLocalRing.maximalIdeal S ∈ associatedPrimes S S)
    (C : BoundedFreeComplex S) (hC : C.Exact) :
    ∃ (ψ : ∀ i, Matrix (Fin (C.n i)) (Fin (C.n (i + 1))) S)
      (P Q : ∀ i, Matrix (Fin (C.n i)) (Fin (C.n i)) S), (∀ i, IsPartialPerm (ψ i)) ∧
        (∀ i, P i * Q i = 1) ∧ (∀ i, Q i * P i = 1) ∧
        (∀ i, ψ i = Q i * C.φ i * P (i + 1)) ∧ ∀ i, P i * ψ i * Q (i + 1) = C.φ i := by
  obtain ⟨D, iso, -, -, hD⟩ := exists_trivial_iso_of_exact hdepth C hC
  have hP i : iso.P i * (iso.P i)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (iso.unit i)
  have hP' i : (iso.P i)⁻¹ * iso.P i = 1 := Matrix.nonsing_inv_mul _ (iso.unit i)
  refine ⟨transportφ C D iso.hn, iso.P, fun i ↦ (iso.P i)⁻¹, fun i ↦
    isPartialPerm_submatrix (D.φ i) (finCongr (iso.hn i)) (finCongr (iso.hn (i + 1))) (hD i),
    hP, hP', fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [Matrix.mul_assoc, ← iso.comm i, ← Matrix.mul_assoc, hP', Matrix.one_mul]
  · rw [iso.comm i, Matrix.mul_assoc, hP, Matrix.mul_one]

/-- Over a Noetherian local ring whose maximal ideal is an associated prime, an exact complex
`0 → S^{n_{e+1}} → ⋯ → S^{n_0}` of finite free modules has at each `k ≤ e` rank
`n_{k+1} - n_{k+2} + ⋯ ± n_{e+1}` and unit determinantal ideal. -/
private lemma rank_eq_and_minorIdeal_eq_top_of_exact_of_depthZero
    {S : Type*} [CommRing S] [IsNoetherianRing S] [IsLocalRing S]
    (hdepth : IsLocalRing.maximalIdeal S ∈ associatedPrimes S S)
    (e : ℕ) (n : ℕ → ℕ) (A : ∀ i, Matrix (Fin (n i)) (Fin (n (i + 1))) S)
    (hn0 : ∀ i, e + 1 < i → n i = 0) (hA : ∀ k, A k * A (k + 1) = 0)
    (hex : ∀ k ≤ e + 1, LinearMap.ker (A k).mulVecLin = LinearMap.range (A (k + 1)).mulVecLin) :
    ∀ k ≤ e, ((rank (A k) : ℤ)
        = ∑ t ∈ Finset.range (e + 1 - k), (-1) ^ t * (n (k + 1 + t) : ℤ))
      ∧ minorIdeal (A k) = ⊤ := by
  obtain ⟨ψ, P, Q, hψpp, hPl, hPr, hψconj, hback⟩ :=
    exists_isPartialPerm_of_exact hdepth ⟨e + 1, n, A, hn0, hA⟩ hex
  have hrank (i : ℕ) : rank (ψ i) = rank (A i) := rank_eq_of_eq_mul_mul (hψconj i).symm (hback i)
  have hminor (i : ℕ) : minorIdeal (ψ i) = minorIdeal (A i) :=
    minorIdeal_eq_of_eq_mul_mul (hψconj i).symm (hback i)
  have hψ (i : ℕ) : ψ i * ψ (i + 1) = 0 ∧
      (LinearMap.ker (A i).mulVecLin ≤ LinearMap.range (A (i + 1)).mulVecLin →
        LinearMap.ker (ψ i).mulVecLin ≤ LinearMap.range (ψ (i + 1)).mulVecLin) := by
    rw [hψconj i, hψconj (i + 1)]
    exact mul_eq_zero_and_ker_le_range_of_conj (hPl i) (hPl (i + 1)) (hPr (i + 1)) (hPl (i + 2))
      (hA i)
  have hadd : ∀ k ≤ e, rank (A k) + rank (A (k + 1)) = n (k + 1) := fun k hk ↦ by
    rw [← hrank k, ← hrank (k + 1)]
    exact rank_add_rank_of_exact (hψpp k) (hψpp (k + 1)) (hψ k).1 ((hψ k).2 (hex k (by lia)).le)
  have htop : rank (A (e + 1)) = 0 := by
    have h0 : n (e + 1 + 1) = 0 := hn0 _ (by lia)
    exact Nat.le_zero.mp (h0 ▸ rank_le_m (A (e + 1)))
  intro k hk
  refine ⟨cast_eq_alternating_sum_of_add_eq hadd htop k hk, ?_⟩
  rw [← hminor k]
  exact minorIdeal_eq_top_of_isPartialPerm (hψpp k)

/-! ### Truncating a complex to the degrees its exactness data cover -/

/-- The ranks of a complex, truncated above degree `E`: `n i` for `i ≤ E` and `0` above. -/
def truncRank (E : ℕ) (n : ℕ → ℕ) (i : ℕ) : ℕ := if i ≤ E then n i else 0

/-- The truncated rank is at most $n_i$. -/
lemma truncRank_le (E : ℕ) (n : ℕ → ℕ) (i : ℕ) : truncRank E n i ≤ n i := by
  rw [truncRank]
  split
  · exact le_rfl
  · exact Nat.zero_le _

/-- The truncated rank is $n_i$ for `i ≤ E`. -/
lemma truncRank_of_le {E i : ℕ} (n : ℕ → ℕ) (h : i ≤ E) : truncRank E n i = n i := by
  simp [truncRank, h]

/-- The truncated rank is `0` for `i > E`. -/
lemma truncRank_of_lt {E i : ℕ} (n : ℕ → ℕ) (h : E < i) : truncRank E n i = 0 := by
  simp [truncRank, Nat.not_le.mpr h]

/-- Below the truncation degree the inclusion of index types is a bijection. -/
def truncEquiv {E i : ℕ} (n : ℕ → ℕ) (h : i ≤ E) :
    Fin (truncRank E n i) ≃ Fin (n i) := finCongr (truncRank_of_le n h)

/-- The differentials of a complex, truncated above degree `E`. -/
def truncMat {S : Type*} (E : ℕ) (n : ℕ → ℕ)
    (A : ∀ i, Matrix (Fin (n i)) (Fin (n (i + 1))) S) (i : ℕ) :
    Matrix (Fin (truncRank E n i)) (Fin (truncRank E n (i + 1))) S :=
  (A i).submatrix (Fin.castLE (truncRank_le E n i)) (Fin.castLE (truncRank_le E n (i + 1)))

/-- The truncated matrix in degrees `i, i + 1 ≤ E` is `A i`, reindexed. -/
lemma truncMat_eq {S : Type*} {E : ℕ} (n : ℕ → ℕ)
    (A : ∀ i, Matrix (Fin (n i)) (Fin (n (i + 1))) S) {i : ℕ}
    (hi : i ≤ E) (hi1 : i + 1 ≤ E) :
    truncMat E n A i = (A i).submatrix (truncEquiv n hi) (truncEquiv n hi1) := rfl

/-- A matrix with no columns is zero. -/
lemma matrix_eq_zero_of_ncols {S : Type*} [CommRing S] {a b : ℕ} (hb : b = 0)
    (M : Matrix (Fin a) (Fin b) S) : M = 0 := by
  ext i j
  exact absurd j.isLt (by lia)

/-- Every submodule of a free module on an empty index type is `⊥`. -/
private lemma submodule_eq_bot_of_ncols {S : Type*} [CommRing S] {b : ℕ} (hb : b = 0)
    (p : Submodule S (Fin b → S)) : p = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun x _ ↦ funext fun i ↦ absurd i.isLt (by lia)

/-- An injective matrix map stays injective when its rows and columns are reindexed. -/
lemma ker_mulVecLin_submatrix_eq_bot {S : Type*} [CommRing S] {a b a' b' : ℕ}
    (M : Matrix (Fin a) (Fin b) S) (α : Fin a' ≃ Fin a) (β : Fin b' ≃ Fin b)
    (h : Function.Injective M.mulVecLin) :
    LinearMap.ker (M.submatrix α β).mulVecLin = ⊥ := by
  rw [Matrix.mulVecLin_submatrix (α : Fin a' → Fin a) β M, LinearMap.ker_eq_bot]
  simp only [LinearMap.coe_comp]
  exact (LinearMap.funLeft_injective_of_surjective S S _ α.surjective).comp
    (h.comp (LinearMap.funLeft_injective_of_surjective S S _ β.symm.surjective))

/-- If `A k * A (k + 1) = 0` for `k < e`, the truncation above degree `e + 1` is a complex. -/
lemma truncMat_mul_truncMat_eq_zero {S : Type*} [CommRing S] {e : ℕ} {n : ℕ → ℕ}
    {A : ∀ i, Matrix (Fin (n i)) (Fin (n (i + 1))) S} (hA : ∀ k < e, A k * A (k + 1) = 0)
    (k : ℕ) : truncMat (e + 1) n A k * truncMat (e + 1) n A (k + 1) = 0 := by
  by_cases hk : k < e
  · rw [truncMat_eq n A (by lia) (show k + 1 ≤ e + 1 by lia), truncMat_eq n A (by lia) (by lia),
      Matrix.submatrix_mul_equiv (A k) (A (k + 1)) _ (truncEquiv n (by lia)) _, hA k hk]
    rfl
  · exact matrix_eq_zero_of_ncols (truncRank_of_lt n (by lia)) _

/-- If a complex is injective at the degree `e + 1` and exact at the spots below, then the complex
truncated above degree `e + 1` is exact. -/
private lemma ker_truncMat_eq_range {S : Type*} [CommRing S] {e : ℕ} {n : ℕ → ℕ}
    {A : ∀ i, Matrix (Fin (n i)) (Fin (n (i + 1))) S} (hinj : Function.Injective (A e).mulVecLin)
    (hex : ∀ k < e, LinearMap.ker (A k).mulVecLin = LinearMap.range (A (k + 1)).mulVecLin)
    {k : ℕ} (hk : k ≤ e + 1) :
    LinearMap.ker (truncMat (e + 1) n A k).mulVecLin
      = LinearMap.range (truncMat (e + 1) n A (k + 1)).mulVecLin := by
  have hz i (hi : e + 1 < i) : truncRank (e + 1) n i = 0 := truncRank_of_lt n hi
  rcases lt_trichotomy k e with hlt | rfl | hgt
  · rw [truncMat_eq n A hk (show k + 1 ≤ e + 1 by lia), truncMat_eq n A (by lia) (by lia)]
    exact exact_eqn_reindex (A k) (A (k + 1)) (truncEquiv n hk) (truncEquiv n (by lia))
      (truncEquiv n (by lia)) (hex k hlt)
  · rw [truncMat_eq n A hk le_rfl, ker_mulVecLin_submatrix_eq_bot (A k) _ _ hinj]
    exact (range_eq_bot_of_zero_source (hz _ (by lia)) _).symm
  · exact (submodule_eq_bot_of_ncols (hz _ (by lia)) _).trans
      (submodule_eq_bot_of_ncols (hz _ (by lia)) _).symm

/-- Over a Noetherian local ring whose maximal ideal is an associated prime, a complex of finite
free modules that is injective at the top and exact at the spots below has at each `k ≤ e` rank
`n_{k+1} - n_{k+2} + ⋯ ± n_{e+1}` and unit determinantal ideal. -/
lemma rank_eq_and_minorIdeal_eq_top_of_injective_of_exact_of_depthZero
    {S : Type*} [CommRing S] [IsNoetherianRing S] [IsLocalRing S]
    (hdepth : IsLocalRing.maximalIdeal S ∈ associatedPrimes S S)
    (e : ℕ) (n : ℕ → ℕ) (A : ∀ i, Matrix (Fin (n i)) (Fin (n (i + 1))) S)
    (hA : ∀ k < e, A k * A (k + 1) = 0)
    (hinj : Function.Injective (A e).mulVecLin)
    (hex : ∀ k < e, LinearMap.ker (A k).mulVecLin = LinearMap.range (A (k + 1)).mulVecLin) :
    ∀ k ≤ e, ((rank (A k) : ℤ)
        = ∑ t ∈ Finset.range (e + 1 - k), (-1) ^ t * (n (k + 1 + t) : ℤ))
      ∧ minorIdeal (A k) = ⊤ := by
  have hmain := rank_eq_and_minorIdeal_eq_top_of_exact_of_depthZero hdepth e
    (truncRank (e + 1) n) (truncMat (e + 1) n A) (fun _ hi ↦ truncRank_of_lt n hi)
    (truncMat_mul_truncMat_eq_zero hA) fun _ hk ↦ ker_truncMat_eq_range hinj hex hk
  intro k hk
  obtain ⟨hr, hI⟩ := hmain k hk
  have h1 : k ≤ e + 1 := by lia
  have h2 : k + 1 ≤ e + 1 := by lia
  rw [truncMat_eq n A h1 h2, rank_submatrix_equiv] at hr
  rw [truncMat_eq n A h1 h2, minorIdeal_submatrix_equiv] at hI
  refine ⟨hr.trans (Finset.sum_congr rfl fun t ht ↦ ?_), hI⟩
  rw [Finset.mem_range] at ht
  rw [truncRank_of_le n (show k + 1 + t ≤ e + 1 by lia)]

end DepthZero

end DCAG.Depth.BuchsbaumEisenbud
