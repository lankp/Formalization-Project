/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Henselian/FiniteType/Basic/ProductOfLocalRings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

import Std.Tactic.BVDecide.Normalize.Prop
import Preliminaries.CommutativeAlgebra.Artinian.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ENatToNat
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.RingTheory.Localization.Away.Lemmas
import Mathlib.Order.CompletePartialOrder
public import Preliminaries.CommutativeAlgebra.Henselian.FiniteType.Basic.QuasiFiniteSplit
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Sheaves.Init

/-!
# Finite algebras over a henselian local ring as products of local rings

## Main results

* `exists_isIdempotentElem_isLocalRing_of_quasiFiniteAt`: an idempotent isolating a prime at which
  an algebra of finite type is quasi-finite.
* `exists_completeOrthogonalIdempotents_isLocalRing`: a finite algebra over a henselian local ring
  is a finite product of local rings.
-/

@[expose] public section

universe u v

/-- An idempotent that lies in every maximal ideal is zero. -/
private lemma IsIdempotentElem.eq_zero_of_forall_mem {A : Type*} [CommRing A] {x : A}
    (hx : IsIdempotentElem x) (h : ∀ m : MaximalSpectrum A, x ∈ m.asIdeal) : x = 0 :=
  hx.eq_zero_of_mem_jacobson (Ideal.mem_sInf.mpr fun {m} hm ↦ h ⟨m, hm.2⟩)

/-- Let `A` have finitely many maximal ideals `m`, and for each of them an idempotent `g m ∉ m` that
lies in all the others. The `g m` form a complete orthogonal family. -/
private lemma completeOrthogonalIdempotents_of_forall_mem {A : Type*} [CommRing A]
    [Fintype (MaximalSpectrum A)] {g : MaximalSpectrum A → A} (hg : ∀ m, IsIdempotentElem (g m))
    (hgn : ∀ m, g m ∉ m.asIdeal) (hgm : ∀ m n, n ≠ m → g m ∈ n.asIdeal) :
    CompleteOrthogonalIdempotents g := by
  classical
  have ho : OrthogonalIdempotents g := ⟨hg, fun i j hij ↦
    ((hg i).mul (hg j)).eq_zero_of_forall_mem fun m ↦ by
      obtain rfl | hm := eq_or_ne m i
      · exact Ideal.mul_mem_left _ _ (hgm _ _ hij)
      · exact Ideal.mul_mem_right _ _ (hgm _ _ hm)⟩
  refine ⟨ho, (sub_eq_zero.mp
    (ho.isIdempotentElem_sum.one_sub.eq_zero_of_forall_mem fun m ↦ ?_)).symm⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), ← sub_sub]
  refine sub_mem ?_ (sum_mem fun n hn ↦ hgm _ _ (Finset.ne_of_mem_erase hn).symm)
  exact (m.isMaximal.isPrime.mem_or_mem
    ((hg m).mul_one_sub_self.symm ▸ zero_mem m.asIdeal)).resolve_left (hgn m)

/-- Let `S` be of finite type over a henselian local ring `R` and quasi-finite at a prime `𝔮` over
the maximal ideal. There is an idempotent `g ∉ 𝔮` that lies in every other prime over the maximal
ideal, such that `S ⧸ (1 - g)` is local and finite over `R`. -/
lemma exists_isIdempotentElem_isLocalRing_of_quasiFiniteAt (R : Type u) [CommRing R]
    [HenselianLocalRing R] (S : Type v) [CommRing S] [Algebra R S] [Algebra.FiniteType R S]
    (𝔮 : Ideal S) [𝔮.IsPrime] [𝔮.LiesOver (IsLocalRing.maximalIdeal R)]
    [Algebra.QuasiFiniteAt R 𝔮] :
    ∃ g : S, IsIdempotentElem g ∧ g ∉ 𝔮 ∧ Module.Finite R (S ⧸ Ideal.span {1 - g}) ∧
      IsLocalRing (S ⧸ Ideal.span {1 - g}) ∧
      (∀ M : Ideal (S ⧸ Ideal.span {1 - g}), M.IsMaximal → M.under S = 𝔮) ∧
      ∀ (𝔮' : Ideal S) [𝔮'.IsPrime] [𝔮'.LiesOver (IsLocalRing.maximalIdeal R)],
        𝔮' ≠ 𝔮 → g ∈ 𝔮' := by
  obtain ⟨g, hg, _, hgn, hgm⟩ := exists_isIdempotentElem_forall_mem_of_quasiFiniteAt R S 𝔮
  have hle : Ideal.span {1 - g} ≤ 𝔮 := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact (‹𝔮.IsPrime›.mem_or_mem (hg.mul_one_sub_self.symm ▸ zero_mem 𝔮)).resolve_left hgn
  have : Nontrivial (S ⧸ Ideal.span {1 - g}) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top ‹𝔮.IsPrime›.ne_top hle)
  have hunder (M : Ideal (S ⧸ Ideal.span {1 - g})) (hM : M.IsMaximal) : M.under S = 𝔮 := by
    have : (M.under S).LiesOver (IsLocalRing.maximalIdeal R) := ⟨by
      rw [Ideal.under_under]
      exact (IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal _)).symm⟩
    by_contra hne
    refine (inferInstance : (M.under S).IsPrime).ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
    have h : 1 - g ∈ M.under S := by
      rw [Ideal.under_def, Ideal.mem_comap, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
      exact zero_mem M
    simpa using add_mem h (hgm (M.under S) hne)
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (S ⧸ Ideal.span {1 - g})
  exact ⟨g, hg, hgn, inferInstance, .of_unique_max_ideal ⟨M, hM, fun N hN ↦
    Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
      ((hunder N hN).trans (hunder M hM).symm)⟩, hunder, hgm⟩

/-- A finite algebra `A` over a henselian local ring has a complete orthogonal family of idempotents
`e i` with local quotients `A ⧸ (1 - e i)`. See also [EGA, IV 18.5.11], [SGA, 3 VIIB 2.9],
[SGA, 3 XV 3.9], [EGA, IV 18.5.9], [SGA, 4 VIII 4.1]. -/
lemma exists_completeOrthogonalIdempotents_isLocalRing (R : Type u) [CommRing R]
    [HenselianLocalRing R] (A : Type v) [CommRing A] [Algebra R A] [Module.Finite R A] :
    ∃ (n : ℕ) (e : Fin n → A), CompleteOrthogonalIdempotents e ∧
      ∀ i, IsLocalRing (A ⧸ Ideal.span {1 - e i}) := by
  have hover (m : MaximalSpectrum A) : m.asIdeal.LiesOver (IsLocalRing.maximalIdeal R) :=
    ⟨(IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal _)).symm⟩
  have := (qf_primesOver_maximal_finite R A).to_subtype
  have : Finite (MaximalSpectrum A) := .of_injective
    (fun m ↦ (⟨m.asIdeal, inferInstance, hover m, inferInstance⟩ :
      {𝔮 : Ideal A | ∃ _ : 𝔮.IsPrime, 𝔮.LiesOver (IsLocalRing.maximalIdeal R) ∧
        Algebra.QuasiFiniteAt R 𝔮}))
    fun _ _ h ↦ MaximalSpectrum.ext (congrArg Subtype.val h)
  have := Fintype.ofFinite (MaximalSpectrum A)
  choose g hg hgn _ hloc _ hgm using fun m : MaximalSpectrum A ↦
    exists_isIdempotentElem_isLocalRing_of_quasiFiniteAt R A m.asIdeal
  have hgm' (m n : MaximalSpectrum A) (h : n ≠ m) : g m ∈ n.asIdeal :=
    hgm m n.asIdeal fun h' ↦ h (MaximalSpectrum.ext h')
  exact ⟨_, g ∘ (Fintype.equivFin _).symm, (CompleteOrthogonalIdempotents.equiv _).mpr
    (completeOrthogonalIdempotents_of_forall_mem hg hgn hgm'),
    fun _ ↦ hloc _⟩
