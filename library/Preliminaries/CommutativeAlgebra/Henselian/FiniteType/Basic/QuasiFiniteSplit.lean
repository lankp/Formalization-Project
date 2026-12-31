/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Henselian/FiniteType/Basic/QuasiFiniteSplit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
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
public import Mathlib.RingTheory.Etale.QuasiFinite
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
public import Preliminaries.CommutativeAlgebra.Henselian.FiniteType.Basic.EtaleSection

/-!
# The quasi-finite part of an algebra over a henselian local ring

## Main results

* `exists_isIdempotentElem_finite_not_quasiFiniteAt`: an algebra of finite type over a henselian
  local ring is the product of a finite algebra and one that is quasi-finite at no prime over the
  maximal ideal, given by an idempotent. -/

@[expose] public section

universe u v

open TensorProduct

/-- Let `σ : R' → R` and `φ : T → B` be surjective, with `φ` semilinear over `σ`, and let `φ e = 1`.
If `T_e` is finite over `R'`, then `B` is finite over `R`. -/
private lemma finite_of_finite_away {R R' T B : Type*} [CommRing R] [CommRing R'] [CommRing T]
    [CommRing B] [Algebra R' T] [Algebra R B] {σ : R' →+* R} (hσ : Function.Surjective σ)
    {φ : T →+* B} (hφ : Function.Surjective φ)
    (h : ∀ x, φ (algebraMap R' T x) = algebraMap R B (σ x)) {e : T} (he : φ e = 1)
    [Module.Finite R' (Localization.Away e)] : Module.Finite R B := by
  let Φ : Localization.Away e →+* B := IsLocalization.Away.lift e (g := φ) (by simp [he])
  have hΦ (t : T) : Φ (algebraMap T _ t) = φ t := IsLocalization.Away.lift_eq e _ t
  have : RingHomSurjective σ := ⟨hσ⟩
  let L : Localization.Away e →ₛₗ[σ] B :=
    { toFun := Φ
      map_add' := map_add Φ
      map_smul' := fun r x ↦ by
        rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply R' T, hΦ, h,
          Algebra.smul_def] }
  exact .of_surjective L fun b ↦ (hφ b).imp' (algebraMap T _) fun t ht ↦ (hΦ t).trans ht

/-- The map `R' ⊗[R] S → S`, `a ⊗ s ↦ σ a • s`, given by a section `σ : R' → R`. -/
private noncomputable def sectionTensorMap {R R' : Type*} (S : Type*) [CommRing R] [CommRing R']
    [CommRing S] [Algebra R R'] [Algebra R S] (σ : R' →ₐ[R] R) : R' ⊗[R] S →ₐ[R] S :=
  Algebra.TensorProduct.lift ((Algebra.ofId R S).comp σ) (.id R S) fun _ _ ↦ .all _ _

private lemma sectionTensorMap_tmul {R R' S : Type*} [CommRing R] [CommRing R'] [CommRing S]
    [Algebra R R'] [Algebra R S] (σ : R' →ₐ[R] R) (a : R') (s : S) :
    sectionTensorMap S σ (a ⊗ₜ s) = σ a • s := by
  simp [sectionTensorMap, Algebra.ofId_apply, Algebra.smul_def]

private lemma sectionTensorMap_algebraMap {R R' S : Type*} [CommRing R] [CommRing R'] [CommRing S]
    [Algebra R R'] [Algebra R S] (σ : R' →ₐ[R] R) (a : R') :
    sectionTensorMap S σ (algebraMap R' _ a) = algebraMap R S (σ a) := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply, sectionTensorMap_tmul,
    Algebra.algebraMap_eq_smul_one]

/-- Let `σ` be the identity modulo `P`. Modulo an ideal of `R' ⊗[R] S` over `P`, every `x` is
`1 ⊗ δ x` for the map `δ` of `σ`. -/
private lemma mem_iff_one_tmul_sectionTensorMap_mem {R R' S : Type*} [CommRing R] [CommRing R']
    [CommRing S] [Algebra R R'] [Algebra R S] {σ : R' →ₐ[R] R} {P : Ideal R'}
    (hσ : ∀ a, a - algebraMap R R' (σ a) ∈ P) (Q : Ideal (R' ⊗[R] S)) [Q.LiesOver P]
    (x : R' ⊗[R] S) : x ∈ Q ↔ (1 : R') ⊗ₜ[R] sectionTensorMap S σ x ∈ Q := by
  suffices h : x - 1 ⊗ₜ sectionTensorMap S σ x ∈ Q from
    ⟨fun hx ↦ by simpa using sub_mem hx h, fun hx ↦ by simpa using add_mem h hx⟩
  induction x with
  | tmul a b =>
    have h : a ⊗ₜ b - 1 ⊗ₜ sectionTensorMap S σ (a ⊗ₜ b) =
        algebraMap R' (R' ⊗[R] S) (a - algebraMap R R' (σ a)) * (1 ⊗ₜ b) := by
      rw [sectionTensorMap_tmul, ← smul_tmul, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        ← sub_tmul, Algebra.algebraMap_eq_smul_one]
    rw [h]
    exact Q.mul_mem_right _ ((Ideal.mem_of_liesOver Q P _).mp (hσ a))
  | add x y hx hy =>
    rw [map_add, tmul_add, add_sub_add_comm]
    exact add_mem hx hy

/-- Let `S` be of finite type over a henselian local ring `R` and quasi-finite at a prime `𝔮` over
the maximal ideal. There is an idempotent `g ∉ 𝔮` that lies in all other primes over the maximal
ideal, with `S ⧸ (1 - g)` finite over `R`. -/
lemma exists_isIdempotentElem_forall_mem_of_quasiFiniteAt (R : Type u) [CommRing R]
    [HenselianLocalRing R] (S : Type v) [CommRing S] [Algebra R S] [Algebra.FiniteType R S]
    (𝔮 : Ideal S) [𝔮.IsPrime] [𝔮.LiesOver (IsLocalRing.maximalIdeal R)]
    [Algebra.QuasiFiniteAt R 𝔮] :
    ∃ g : S, IsIdempotentElem g ∧ Module.Finite R (S ⧸ Ideal.span {1 - g}) ∧ g ∉ 𝔮 ∧
      ∀ (𝔮' : Ideal S) [𝔮'.IsPrime] [𝔮'.LiesOver (IsLocalRing.maximalIdeal R)],
        𝔮' ≠ 𝔮 → g ∈ 𝔮' := by
  obtain ⟨R', _, _, _, P, _, _, e, he, P', _, _, hcomap, heP', hbij, _, huniq⟩ :=
    Algebra.exists_etale_isIdempotentElem_forall_liesOver_eq (IsLocalRing.maximalIdeal R) 𝔮
  obtain ⟨σ, hσ⟩ := henselian_etale_residue_point_section R R' P hbij
  let δ : R' ⊗[R] S →ₐ[R] S := sectionTensorMap S σ
  have hδ (s : S) : δ (1 ⊗ₜ s) = s := by simp [δ, sectionTensorMap_tmul]
  have hδσ (x : R') := sectionTensorMap_algebraMap (S := S) σ x
  refine ⟨δ e, he.map δ, ?_, fun h ↦ heP'
    ((mem_iff_one_tmul_sectionTensorMap_mem hσ P' e).mpr (hcomap.ge h)), fun 𝔮' _ _ hne ↦ ?_⟩
  · refine finite_of_finite_away (σ := σ.toRingHom) (e := e)
      (φ := (Ideal.Quotient.mk _).comp δ.toRingHom) (fun r ↦ ⟨algebraMap R R' r, σ.commutes r⟩)
      (Ideal.Quotient.mk_surjective.comp fun s ↦ ⟨1 ⊗ₜ s, hδ s⟩)
      (fun x ↦ congrArg (Ideal.Quotient.mk _) (hδσ x)) ?_
    rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, ← map_one (Ideal.Quotient.mk _), RingHom.comp_apply,
      ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  · have : (𝔮'.comap δ.toRingHom).LiesOver P := ⟨Ideal.ext fun x ↦ by
      change x ∈ P ↔ δ (algebraMap R' _ x) ∈ 𝔮'
      rw [hδσ, ← Ideal.mem_of_liesOver 𝔮' (IsLocalRing.maximalIdeal R),
        Ideal.mem_of_liesOver P (IsLocalRing.maximalIdeal R)]
      exact ⟨fun h ↦ by simpa using sub_mem h (hσ x), fun h ↦ by simpa using add_mem (hσ x) h⟩⟩
    by_contra h
    refine hne (.trans ?_ hcomap)
    rw [← huniq (𝔮'.comap δ.toRingHom) inferInstance this h]
    exact Ideal.ext fun s ↦ by simp [hδ]

/-- For idempotents `a` and `b` with `S ⧸ (1 - a)` and `S ⧸ (1 - b)` finite over `R`, the quotient
by `(1 - a) (1 - b)` is finite. -/
private lemma finite_quotient_one_sub_mul {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {a b : S} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    [Module.Finite R (S ⧸ Ideal.span {1 - a})] [Module.Finite R (S ⧸ Ideal.span {1 - b})] :
    Module.Finite R (S ⧸ Ideal.span {1 - (a + b - a * b)}) := by
  let I := Ideal.span {1 - (a + b - a * b)}
  -- multiplication by an idempotent `c` factors through `S ⧸ (1 - c)`
  let m (c : S) (hc : IsIdempotentElem c) : (S ⧸ Ideal.span {1 - c}) →ₗ[S] S ⧸ I :=
    Submodule.liftQ _ (I.mkQ.comp (LinearMap.mulLeft S c)) <| by
      simp [Ideal.span_le, hc.mul_one_sub_self]
  refine .of_surjective (((m a ha).restrictScalars R).coprod ((m b hb).restrictScalars R))
    fun y ↦ ?_
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨(Ideal.Quotient.mk _ s, Ideal.Quotient.mk _ ((1 - a) * s)), ?_⟩
  refine Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨-s, ?_⟩)
  simp only [LinearMap.mulLeft_apply]
  ring

/-- If each `𝔮` of a finite set of ideals has an idempotent `g ∉ 𝔮` with `S ⧸ (1 - g)` finite over
`R`, then one idempotent serves for all of them. -/
private lemma exists_isIdempotentElem_forall_notMem {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {Q : Set (Ideal S)} (hQ : Q.Finite)
    (h : ∀ 𝔮 ∈ Q, ∃ g : S, IsIdempotentElem g ∧ Module.Finite R (S ⧸ Ideal.span {1 - g}) ∧ g ∉ 𝔮) :
    ∃ f : S, IsIdempotentElem f ∧ Module.Finite R (S ⧸ Ideal.span {1 - f}) ∧ ∀ 𝔮 ∈ Q, f ∉ 𝔮 := by
  induction Q, hQ using Set.Finite.induction_on with
  | empty =>
    have : Subsingleton (S ⧸ Ideal.span {1 - (0 : S)}) := by simp
    exact ⟨0, .zero, inferInstance, by simp⟩
  | insert _ _ IH =>
    obtain ⟨a, ha, _, haQ⟩ := IH fun 𝔮 h𝔮 ↦ h 𝔮 (.inr h𝔮)
    obtain ⟨b, hb, _, hbq⟩ := h _ (.inl rfl)
    refine ⟨a + b - a * b, ha.add_sub_mul hb, finite_quotient_one_sub_mul ha hb, ?_⟩
    rintro 𝔮 (rfl | h𝔮) hf
    · refine hbq ?_
      rw [show b = b * (a + b - a * b) by linear_combination (a - 1) * hb.eq]
      exact Ideal.mul_mem_left _ _ hf
    · refine haQ 𝔮 h𝔮 ?_
      rw [show a = a * (a + b - a * b) by linear_combination (b - 1) * ha.eq]
      exact Ideal.mul_mem_left _ _ hf

/-- Let `f` be an idempotent of `S`. If `S ⧸ (f)` is quasi-finite at a prime, then so is `S` at its
preimage. -/
private lemma quasiFiniteAt_comap_quotientMk {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {f : S} (hf : IsIdempotentElem f) (𝔭 : Ideal (S ⧸ Ideal.span {f})) [𝔭.IsPrime]
    [Algebra.QuasiFiniteAt R 𝔭] : Algebra.QuasiFiniteAt R (𝔭.under S) := by
  have : IsLocalization.Away (1 - f) (S ⧸ Ideal.span {f}) :=
    IsLocalization.away_of_isIdempotentElem hf.one_sub (by simp) Ideal.Quotient.mk_surjective
  have : IsLocalization.AtPrime (Localization.AtPrime 𝔭) (𝔭.under S) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (.powers (1 - f)) _ 𝔭
  exact (Algebra.QuasiFinite.iff_of_algEquiv ((IsLocalization.algEquiv (𝔭.under S).primeCompl
    (Localization.AtPrime (𝔭.under S)) (Localization.AtPrime 𝔭)).restrictScalars R)).mpr ‹_›

/-- Let `S` be of finite type over a henselian local ring `R`. There is an idempotent `f` such that
`S ⧸ (1 - f)` is finite over `R` and `S ⧸ (f)` is quasi-finite at no prime over the maximal ideal.
See also [EGA, IV 8.11.4], [SGA, 3 X 4.3], [SGA, 7 IX 2.2.3]. -/
lemma exists_isIdempotentElem_finite_not_quasiFiniteAt (R : Type u) [CommRing R]
    [HenselianLocalRing R] (S : Type v) [CommRing S] [Algebra R S] [Algebra.FiniteType R S] :
    ∃ f : S, IsIdempotentElem f ∧
      Module.Finite R (S ⧸ Ideal.span {1 - f}) ∧
      (∀ (𝔮 : Ideal (S ⧸ Ideal.span {f})) [𝔮.IsPrime],
        𝔮.LiesOver (IsLocalRing.maximalIdeal R) → ¬ Algebra.QuasiFiniteAt R 𝔮) := by
  obtain ⟨f, hf, hfin, hfQ⟩ := exists_isIdempotentElem_forall_notMem (R := R)
    (qf_primesOver_maximal_finite R S) fun 𝔮 ⟨_, _, _⟩ ↦
      (exists_isIdempotentElem_forall_mem_of_quasiFiniteAt R S 𝔮).imp
        fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩
  refine ⟨f, hf, hfin, fun 𝔭 _ _ _ ↦ hfQ (𝔭.under S) ⟨inferInstance, ⟨?_⟩, ?_⟩ ?_⟩
  · rw [Ideal.under_under]
    exact Ideal.LiesOver.over
  · exact quasiFiniteAt_comap_quotientMk hf 𝔭
  · rw [Ideal.under_def, Ideal.mem_comap, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)]
    exact zero_mem _
