/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/FormallySmooth/AdicLifting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Preliminaries.MoreOnAlgebra.Topological
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.LocalRing.Pullback
import Preliminaries.MoreOnAlgebra.Algebra.AdicTopology.Continuous
import Preliminaries.Tags.StacksAttribute

/-!
# Lifting to adic topological rings

A formally smooth homomorphism admits continuous lifts from quotients by closed ideals in an
adic complete ring when a positive power of the quotient ideal lies in an ideal of definition.

## Main results

* `RingHom.FormallySmoothTop.exists_continuous_lift_of_isAdic`: continuous lifting from a
  closed quotient of an adic complete ring.

## References

* [Stacks Project, Tag 07NJ](https://stacks.math.columbia.edu/tag/07NJ)
-/

@[expose] public section

universe u v w

namespace RingHom.FormallySmoothTop

private theorem discrete_quotient_of_adic_power
    {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (I K : Ideal A) (hI : IsAdic I) {n : ℕ} (hIK : I ^ n ≤ K) :
    DiscreteTopology (A ⧸ K) := by
  have hpowOpen : IsOpen ((I ^ n : Ideal A) : Set A) := (isAdic_iff.mp hI).1 n
  have himage : Ideal.Quotient.mk K '' ((I ^ n : Ideal A) : Set A) =
      ({0} : Set (A ⧸ K)) := by
    ext y
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hIK hx)
    · rintro rfl
      exact ⟨0, (I ^ n).zero_mem, by simp⟩
  have hzero : IsOpen ({0} : Set (A ⧸ K)) := by
    rw [← himage]
    exact QuotientRing.isOpenMap_coe K _ hpowOpen
  exact discreteTopology_iff_isOpen_singleton_zero.mpr hzero

private theorem sup_square_le {A : Type*} [CommRing A]
    (P Q T : Ideal A) (hPP : P * P ≤ T) (hPQ : P * Q ≤ T)
    (hQP : Q * P ≤ T) (hQQ : Q * Q ≤ T) :
    (P ⊔ Q) ^ 2 ≤ T := by
  rw [pow_two, Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
  exact sup_le (sup_le hPP hPQ) (sup_le hQP hQQ)

private theorem exists_formallySmooth_lift
    {R : Type u} {S : Type v} {E : Type w} {B : Type w}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
    [CommRing E] [TopologicalSpace E] [DiscreteTopology E]
    [CommRing B] [TopologicalSpace B] [DiscreteTopology B]
    (f : R →+* S) (hfs : FormallySmoothTop.{w} f)
    (p : E →+* B) (hp : Function.Surjective p)
    (g : R →+* E) (hg : Continuous g)
    (ψ : S →+* B) (hψ : Continuous ψ)
    (hcomm : ψ.comp f = p.comp g)
    (hker : (RingHom.ker p) ^ 2 = ⊥) :
    ∃ φ : S →+* E, Continuous φ ∧ φ.comp f = g ∧ p.comp φ = ψ := by
  let L := RingHom.ker p
  let e : E ⧸ L ≃+* B := RingHom.quotientKerEquivOfSurjective hp
  let ψ' : S →+* E ⧸ L := e.symm.toRingHom.comp ψ
  let : DiscreteTopology (E ⧸ L) :=
    QuotientAddGroup.discreteTopology (isOpen_discrete (L : Set E))
  have hψ' : Continuous ψ' :=
    (continuous_of_discreteTopology : Continuous (e.symm : B → E ⧸ L)).comp hψ
  have he_mk (x : E) : e (Ideal.Quotient.mk L x) = p x :=
    RingHom.quotientKerEquivOfSurjective_apply_mk hp x
  have hcomm' : ψ'.comp f = (Ideal.Quotient.mk L).comp g := by
    ext r
    apply e.injective
    change e (e.symm (ψ (f r))) = e (Ideal.Quotient.mk L (g r))
    rw [RingEquiv.apply_symm_apply, he_mk]
    exact DFunLike.congr_fun hcomm r
  obtain ⟨φ, hφc, hφf, hφq⟩ := hfs E L hker g hg ψ' hψ' hcomm'
  refine ⟨φ, hφc, hφf, ?_⟩
  ext s
  calc
    p (φ s) = e (Ideal.Quotient.mk L (φ s)) := (he_mk _).symm
    _ = e (ψ' s) := congrArg e (DFunLike.congr_fun hφq s)
    _ = ψ s := by simp [ψ']

private theorem continuous_factor_quotient_adic_discrete
    {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (J K : Ideal A) (hJK : J ≤ K) :
    Continuous (Ideal.Quotient.factor hJK : A ⧸ J →+* A ⧸ K) := by
  rw [(QuotientRing.isOpenQuotientMap_mk J).isQuotientMap.continuous_iff]
  have hmk : Continuous (Ideal.Quotient.mk K : A → A ⧸ K) :=
    (QuotientRing.isOpenQuotientMap_mk K).isQuotientMap.continuous
  convert hmk using 1
  ext x
  simp

/-- Reducing a lift modulo a larger ideal preserves compatibility with the base map. -/
private theorem factor_comp_comp_eq_mk_comp
    {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
    (f : R →+* S) (g : R →+* A) {J K : Ideal A} (h : J ≤ K) {φ : S →+* A ⧸ J}
    (hφ : φ.comp f = (Ideal.Quotient.mk J).comp g) :
    ((Ideal.Quotient.factor h).comp φ).comp f = (Ideal.Quotient.mk K).comp g := by
  rw [RingHom.comp_assoc, hφ, ← RingHom.comp_assoc, Ideal.Quotient.factor_comp_mk]

private theorem quotient_factor_ker_sq
    {A : Type*} [CommRing A] {K₁ K₂ : Ideal A}
    (h₁₂ : K₁ ≤ K₂) (h₂₁ : K₂ ^ 2 ≤ K₁) :
    (RingHom.ker (Ideal.Quotient.factor h₁₂)) ^ 2 = ⊥ := by
  rw [Ideal.Quotient.factor_ker h₁₂, ← Ideal.map_pow]
  apply (Ideal.map_eq_bot_iff_le_ker _).2
  simpa [Ideal.mk_ker] using h₂₁

private theorem exists_lift_quotient_step
    {R : Type u} {S : Type v} {A : Type w}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (f : R →+* S) (hfs : FormallySmoothTop.{w} f)
    (I : Ideal A) (hI : IsAdic I)
    (g : R →+* A) (hg : Continuous g)
    (K₁ K₂ : Ideal A) (h₁₂ : K₁ ≤ K₂) (h₂₁ : K₂ ^ 2 ≤ K₁)
    {n : ℕ} (hIK : I ^ n ≤ K₁)
    (ψ : S →+* A ⧸ K₂)
    (hψ : Continuous ψ)
    (hcomm : ψ.comp f = (Ideal.Quotient.mk K₂).comp g) :
    ∃ φ : S →+* A ⧸ K₁,
      Continuous φ ∧
      φ.comp f = (Ideal.Quotient.mk K₁).comp g ∧
      (Ideal.Quotient.factor h₁₂).comp φ = ψ := by
  let : DiscreteTopology (A ⧸ K₁) := discrete_quotient_of_adic_power I K₁ hI hIK
  let : DiscreteTopology (A ⧸ K₂) :=
    discrete_quotient_of_adic_power I K₂ hI (le_trans hIK h₁₂)
  have hg' : Continuous ((Ideal.Quotient.mk K₁).comp g) :=
    (QuotientRing.isOpenQuotientMap_mk K₁).isQuotientMap.continuous.comp hg
  exact exists_formallySmooth_lift f hfs
    (Ideal.Quotient.factor h₁₂) (Ideal.Quotient.factor_surjective h₁₂)
    ((Ideal.Quotient.mk K₁).comp g) hg' ψ hψ hcomm (quotient_factor_ker_sq h₁₂ h₂₁)

/-- The ideal `J ^ (t n) + I ^ n`. -/
private abbrev gridIdeal {A : Type*} [CommRing A]
    (J I : Ideal A) (t n : ℕ) : Ideal A := J ^ (t * n) ⊔ I ^ n

/-- The ideal `J + I ^ n`. -/
private abbrev quotientIdeal {A : Type*} [CommRing A]
    (J I : Ideal A) (n : ℕ) : Ideal A := J ⊔ I ^ n

private theorem grid_ideal_power_le
    {A : Type*} [CommRing A] (J I : Ideal A) (t n : ℕ)
    (hJI : J ^ t ≤ I) : J ^ (t * n) ≤ I ^ n := by
  rw [pow_mul]
  exact Ideal.pow_right_mono hJI n

private theorem grid_ideal_succ_le {A : Type*} [CommRing A] (J I : Ideal A) (t n : ℕ) :
    gridIdeal J I t (n + 1) ≤ gridIdeal J I t n :=
  sup_le ((Ideal.pow_le_pow_right (Nat.mul_le_mul_left t n.le_succ)).trans le_sup_left)
    ((Ideal.pow_le_pow_right n.le_succ).trans le_sup_right)

private theorem grid_ideal_le_quotient_ideal {A : Type*} [CommRing A] (J I : Ideal A) {t : ℕ}
    (hJI : J ^ t ≤ I) (n : ℕ) : gridIdeal J I t n ≤ quotientIdeal J I n :=
  sup_le ((grid_ideal_power_le J I t n hJI).trans le_sup_right) le_sup_right

private theorem grid_ideal_square_le
    {A : Type*} [CommRing A] (J I : Ideal A) (t n : ℕ)
    (hn : 1 ≤ n) (hJI : J ^ t ≤ I) :
    (gridIdeal J I t n) ^ 2 ≤ gridIdeal J I t (n + 1) := by
  let P := J ^ (t * n)
  let Q := I ^ n
  let T := J ^ (t * (n + 1)) ⊔ I ^ (n + 1)
  have hP : P ≤ Q := grid_ideal_power_le J I t n hJI
  have ht_le : t ≤ t * n := by simpa using Nat.mul_le_mul_left t hn
  have hPP : P * P ≤ T := by
    apply le_trans ?_ (le_sup_left : J ^ (t * (n + 1)) ≤ T)
    calc
      P * P = J ^ (t * n + t * n) := by
        simp [P, ← pow_add]
      _ ≤ J ^ (t * (n + 1)) :=
        Ideal.pow_le_pow_right (by nlinarith [ht_le])
  have hPQ : P * Q ≤ T := by
    apply le_trans ?_ (le_sup_right : I ^ (n + 1) ≤ T)
    calc
      P * Q ≤ I ^ n * I ^ n := Ideal.mul_mono hP le_rfl
      _ = I ^ (n + n) := (pow_add I n n).symm
      _ ≤ I ^ (n + 1) := Ideal.pow_le_pow_right (by lia)
  have hQP : Q * P ≤ T := by rwa [mul_comm Q P]
  have hQQ : Q * Q ≤ T := by
    apply le_trans ?_ (le_sup_right : I ^ (n + 1) ≤ T)
    calc
      Q * Q = I ^ (n + n) := by simp [Q, ← pow_add]
      _ ≤ I ^ (n + 1) := Ideal.pow_le_pow_right (by lia)
  simpa [P, Q, T, gridIdeal] using sup_square_le P Q T hPP hPQ hQP hQQ

/-- Two classes modulo `P` and `Q` with the same image modulo `C ≤ P ⊔ Q` have a common
representative. -/
private theorem exists_mk_eq_mk {A : Type*} [CommRing A] {P Q C : Ideal A} (hP : P ≤ C) (hQ : Q ≤ C)
    (hC : C ≤ P ⊔ Q) (x : A ⧸ P) (y : A ⧸ Q)
    (h : Ideal.Quotient.factor hP x = Ideal.Quotient.factor hQ y) :
    ∃ a, Ideal.Quotient.mk P a = x ∧ Ideal.Quotient.mk Q a = y := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.mk_eq_mk_iff_sub_mem] at h
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp (hC h)
  refine ⟨x - p, ?_, ?_⟩ <;> rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  · simpa using P.neg_mem hp
  · rwa [sub_right_comm, ← hpq, add_sub_cancel_left]

/-- Compatible maps to `A ⧸ P` and `A ⧸ Q` lift to `A ⧸ K` if `K ≤ P ⊓ Q` contains `P ^ 2`. -/
private theorem exists_lift_quotient_of_compatible
    {R : Type u} {S : Type v} {A : Type w}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (f : R →+* S) (hfs : FormallySmoothTop.{w} f) (I : Ideal A) (hI : IsAdic I)
    (g : R →+* A) (hg : Continuous g) {K P Q C : Ideal A} (hKP : K ≤ P) (hKQ : K ≤ Q)
    (hP : P ≤ C) (hQ : Q ≤ C) (hC : C ≤ P ⊔ Q) (hsq : P ^ 2 ≤ K) {n : ℕ} (hIK : I ^ n ≤ K)
    {φ : S →+* A ⧸ P} (hφ : Continuous φ) (hφf : φ.comp f = (Ideal.Quotient.mk P).comp g)
    {ψ : S →+* A ⧸ Q} (hψ : Continuous ψ) (hψf : ψ.comp f = (Ideal.Quotient.mk Q).comp g)
    (h : (Ideal.Quotient.factor hP).comp φ = (Ideal.Quotient.factor hQ).comp ψ) :
    ∃ θ : S →+* A ⧸ K, Continuous θ ∧ θ.comp f = (Ideal.Quotient.mk K).comp g ∧
      (Ideal.Quotient.factor hKP).comp θ = φ ∧ (Ideal.Quotient.factor hKQ).comp θ = ψ := by
  have : DiscreteTopology (A ⧸ K) := discrete_quotient_of_adic_power I K hI hIK
  have : DiscreteTopology (A ⧸ P) := discrete_quotient_of_adic_power I P hI (hIK.trans hKP)
  have : DiscreteTopology (A ⧸ Q) := discrete_quotient_of_adic_power I Q hI (hIK.trans hKQ)
  let W := RingHom.pullback (Ideal.Quotient.factor hP) (Ideal.Quotient.factor hQ)
  let p : S →+* W := (φ.prod ψ).codRestrict W fun s ↦ DFunLike.congr_fun h s
  let q : A ⧸ K →+* W :=
    ((Ideal.Quotient.factor hKP).prod (Ideal.Quotient.factor hKQ)).codRestrict W fun x ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl
  have hq : Function.Surjective q := by
    rintro ⟨⟨x, y⟩, hxy⟩
    obtain ⟨a, ha, hb⟩ := exists_mk_eq_mk hP hQ hC x y hxy
    exact ⟨Ideal.Quotient.mk K a, Subtype.ext (Prod.ext ha hb)⟩
  have hker : RingHom.ker q ^ 2 = ⊥ := by
    refine eq_bot_iff.mpr (le_trans (pow_le_pow_left' ?_ 2) (quotient_factor_ker_sq hKP hsq).le)
    exact fun x hx ↦ congrArg (fun z : W ↦ z.1.1) hx
  obtain ⟨θ, hθ, hθf, hθq⟩ := exists_formallySmooth_lift f hfs q hq ((Ideal.Quotient.mk K).comp g)
    ((QuotientRing.isOpenQuotientMap_mk K).continuous.comp hg) p
    (Continuous.subtype_mk (hφ.prodMk hψ) _)
    (RingHom.ext fun r ↦ Subtype.ext
      (Prod.ext (DFunLike.congr_fun hφf r) (DFunLike.congr_fun hψf r))) hker
  exact ⟨θ, hθ, hθf, RingHom.ext fun s ↦ congrArg (fun k ↦ (k s).1.1) hθq,
    RingHom.ext fun s ↦ congrArg (fun k ↦ (k s).1.2) hθq⟩

private theorem exists_diagonal_lift
    {R : Type u} {S : Type v} {A : Type w}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (f : R →+* S) (hfs : FormallySmoothTop.{w} f)
    (I J : Ideal A) (hI : IsAdic I)
    (g : R →+* A) (hg : Continuous g)
    (t n : ℕ) (hn : 1 ≤ n) (hJI : J ^ t ≤ I)
    (ψ : S →+* A ⧸ J) (hψ : Continuous ψ)
    (hψf : ψ.comp f = (Ideal.Quotient.mk J).comp g)
    (φ : S →+* A ⧸ gridIdeal J I t n)
    (hφc : Continuous φ)
    (hφf : φ.comp f = (Ideal.Quotient.mk (gridIdeal J I t n)).comp g)
    (hφψ : (Ideal.Quotient.factor
      (grid_ideal_le_quotient_ideal J I hJI n)).comp φ =
      (Ideal.Quotient.factor (show J ≤ quotientIdeal J I n from le_sup_left)).comp ψ) :
    ∃ φ' : S →+* A ⧸ gridIdeal J I t (n + 1),
      Continuous φ' ∧
      φ'.comp f = (Ideal.Quotient.mk (gridIdeal J I t (n + 1))).comp g ∧
      ((Ideal.Quotient.factor
        (grid_ideal_succ_le J I t n)).comp φ') = φ ∧
      (Ideal.Quotient.factor
        (grid_ideal_le_quotient_ideal J I hJI (n + 1))).comp φ' =
        (Ideal.Quotient.factor (show J ≤ quotientIdeal J I (n + 1) from le_sup_left)).comp ψ := by
  have hC : quotientIdeal J I (n + 1) ≤ quotientIdeal J I n :=
    sup_le_sup_left (Ideal.pow_le_pow_right n.le_succ) J
  refine exists_lift_quotient_of_compatible f hfs I hI g hg _ _
    (grid_ideal_le_quotient_ideal J I hJI n) hC
    (sup_le (le_sup_left.trans le_sup_right) (le_sup_right.trans le_sup_left))
    (grid_ideal_square_le J I t n hn hJI) (n := n + 1) le_sup_right hφc hφf
    ((continuous_factor_quotient_adic_discrete J _ le_sup_left).comp hψ)
    (factor_comp_comp_eq_mk_comp f g _ hψf) (hφψ.trans ?_)
  rw [← RingHom.comp_assoc, Ideal.Quotient.factor_comp]

private theorem ideal_sup_pow_le_sup_pow
    {A : Type*} [CommRing A] (J I : Ideal A) (n : ℕ) :
    (J ⊔ I) ^ n ≤ J ^ n ⊔ I := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc
      (J ⊔ I) ^ n * (J ⊔ I) ≤ (J ^ n ⊔ I) * (J ⊔ I) :=
        Ideal.mul_mono ih le_rfl
      _ ≤ J ^ (n + 1) ⊔ I := by
        have hPP : J ^ n * J ≤ J ^ (n + 1) ⊔ I := by
          rw [pow_succ]
          exact le_sup_left
        rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
        exact sup_le (sup_le hPP ((Ideal.mul_le_right : J ^ n * I ≤ I).trans le_sup_right))
          (sup_le ((Ideal.mul_le_left : I * J ≤ I).trans le_sup_right)
            ((Ideal.mul_le_left : I * I ≤ I).trans le_sup_right))

private theorem ideal_sup_pow_le_of_pow_le
    {A : Type*} [CommRing A] (J I : Ideal A) (t : ℕ)
    (hJI : J ^ t ≤ I) : (J ⊔ I) ^ t ≤ I :=
  (ideal_sup_pow_le_sup_pow J I t).trans (sup_le hJI le_rfl)

private theorem ideal_pow_le_self
    {A : Type*} [CommRing A] (J : Ideal A) {n : ℕ} (hn : 1 ≤ n) :
    J ^ n ≤ J := by
  simpa using
    (Ideal.pow_le_pow_right (I := J) hn : J ^ n ≤ J ^ 1)

private theorem pow_sup_le_sup {A : Type*} [CommRing A] (J I : Ideal A) {n : ℕ} (hn : 1 ≤ n) :
    J ^ n ⊔ I ≤ J ⊔ I :=
  sup_le ((ideal_pow_le_self J hn).trans le_sup_left) le_sup_right

private theorem ideal_sup_power_square_le
    {A : Type*} [CommRing A] (J I : Ideal A) (n : ℕ) (hn : 1 ≤ n) :
    (J ^ n ⊔ I) ^ 2 ≤ J ^ (n + 1) ⊔ I := by
  have hPP : J ^ n * J ^ n ≤ J ^ (n + 1) ⊔ I := by
    apply le_trans ?_ (le_sup_left : J ^ (n + 1) ≤ J ^ (n + 1) ⊔ I)
    calc
      J ^ n * J ^ n = J ^ (n + n) := by rw [← pow_add]
      _ ≤ J ^ (n + 1) := Ideal.pow_le_pow_right (by lia)
  exact sup_square_le _ _ _ hPP ((Ideal.mul_le_right : J ^ n * I ≤ I).trans le_sup_right)
    ((Ideal.mul_le_left : I * J ^ n ≤ I).trans le_sup_right)
    ((Ideal.mul_le_left : I * I ≤ I).trans le_sup_right)

/-- The lift modulo `K` agrees with the given map modulo `C`. -/
private theorem factor_comp_eq_of_le {S : Type v} {A : Type w} [CommRing S] [CommRing A]
    {C : Ideal A} {ψC : S →+* A ⧸ C} {K : Ideal A} (hCK : C ≤ K) (hKC : K ≤ C) :
    (Ideal.Quotient.factor hKC).comp ((Ideal.Quotient.factor hCK).comp ψC) = ψC := by
  rw [← RingHom.comp_assoc, Ideal.Quotient.factor_comp]
  have heq : hCK.trans hKC = le_rfl := Subsingleton.elim _ _
  rw [heq, Ideal.Quotient.factor_eq]
  simp

private theorem exists_initial_power_lift
    {R : Type u} {S : Type v} {A : Type w}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (f : R →+* S) (hfs : FormallySmoothTop.{w} f)
    (I J : Ideal A) (hI : IsAdic I)
    (g : R →+* A) (hg : Continuous g)
    (ψ : S →+* A ⧸ J) (hψ : Continuous ψ)
    (hψf : ψ.comp f = (Ideal.Quotient.mk J).comp g) (n : ℕ) :
    ∃ φ : S →+* A ⧸ (J ^ (n + 1) ⊔ I),
      Continuous φ ∧
      φ.comp f = (Ideal.Quotient.mk (J ^ (n + 1) ⊔ I)).comp g ∧
      (Ideal.Quotient.factor (pow_sup_le_sup J I n.succ_pos)).comp φ =
        (Ideal.Quotient.factor (show J ≤ J ⊔ I from le_sup_left)).comp ψ := by
  let C := J ⊔ I
  let ψC : S →+* A ⧸ C :=
    (Ideal.Quotient.factor (show J ≤ C from le_sup_left)).comp ψ
  have hψCc : Continuous ψC :=
    (continuous_factor_quotient_adic_discrete J C le_sup_left).comp hψ
  have hψCf : ψC.comp f = (Ideal.Quotient.mk C).comp g := by
    exact factor_comp_comp_eq_mk_comp f g _ hψf
  induction n with
  | zero =>
    have hCK : C ≤ J ^ (0 + 1) ⊔ I := by simp [C]
    exact ⟨(Ideal.Quotient.factor hCK).comp ψC,
      (continuous_factor_quotient_adic_discrete C _ hCK).comp hψCc,
      factor_comp_comp_eq_mk_comp f g _ hψCf, factor_comp_eq_of_le hCK _⟩
  | succ n ih =>
    obtain ⟨φ, hφc, hφf, hφψ⟩ := ih
    have h : J ^ (n + 2) ⊔ I ≤ J ^ (n + 1) ⊔ I :=
      sup_le_sup_right (Ideal.pow_le_pow_right (n + 1).le_succ) I
    obtain ⟨φ', hφ'c, hφ'f, hφ'old⟩ := exists_lift_quotient_step f hfs I hI g hg _ _ h
      (ideal_sup_power_square_le J I (n + 1) (by lia)) (n := 1)
      ((pow_one I).le.trans le_sup_right) φ hφc hφf
    refine ⟨φ', hφ'c, hφ'f, Eq.trans ?_ hφψ⟩
    rw [← hφ'old, ← RingHom.comp_assoc, Ideal.Quotient.factor_comp]

private theorem exists_initial_lift_at_power
    {R : Type u} {S : Type v} {A : Type w}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (f : R →+* S) (hfs : FormallySmoothTop.{w} f)
    (I J : Ideal A) (hI : IsAdic I)
    (g : R →+* A) (hg : Continuous g)
    (ψ : S →+* A ⧸ J) (hψ : Continuous ψ)
    (hψf : ψ.comp f = (Ideal.Quotient.mk J).comp g)
    (t : ℕ) (ht : 1 ≤ t) :
    ∃ φ : S →+* A ⧸ (J ^ t ⊔ I),
      Continuous φ ∧
      φ.comp f = (Ideal.Quotient.mk (J ^ t ⊔ I)).comp g ∧
      (Ideal.Quotient.factor (pow_sup_le_sup J I ht)).comp φ =
        (Ideal.Quotient.factor (show J ≤ J ⊔ I from le_sup_left)).comp ψ := by
  have hsub : t - 1 + 1 = t := Nat.sub_add_cancel ht
  obtain ⟨φ, hφc, hφf, hφψ⟩ :=
    exists_initial_power_lift f hfs I J hI g hg ψ hψ hψf (t - 1)
  have hOldNew : J ^ (t - 1 + 1) ⊔ I ≤ J ^ t ⊔ I := by
    rw [hsub]
  let φ' : S →+* A ⧸ (J ^ t ⊔ I) :=
    (Ideal.Quotient.factor hOldNew).comp φ
  refine ⟨φ', ?_, ?_, ?_⟩
  · change Continuous ((Ideal.Quotient.factor hOldNew).comp φ)
    exact (continuous_factor_quotient_adic_discrete
      (J ^ (t - 1 + 1) ⊔ I) (J ^ t ⊔ I) hOldNew).comp hφc
  · exact factor_comp_comp_eq_mk_comp f g _ hφf
  · change (Ideal.Quotient.factor (pow_sup_le_sup J I ht)).comp
      ((Ideal.Quotient.factor hOldNew).comp φ) = _
    rw [← RingHom.comp_assoc, Ideal.Quotient.factor_comp]
    exact hφψ

private theorem mem_closed_ideal_of_sup_powers
    {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (I J : Ideal A) (hI : IsAdic I) (hJ : IsClosed (J : Set A))
    {x : A} (hx : ∀ n : ℕ, x ∈ J ⊔ I ^ n) : x ∈ J := by
  by_contra hxJ
  have hnhds' : ({y : A | y ∉ J} : Set A) ∈ @nhds A I.adicTopology x := by
    rw [← hI]
    exact hJ.isOpen_compl.mem_nhds hxJ
  obtain ⟨n, -, hsub⟩ := (Ideal.hasBasis_nhds_adic I x).mem_iff.mp hnhds'
  obtain ⟨j, hj, i, hi, hji⟩ := Submodule.mem_sup.mp (hx n)
  have hplus : j ∈ (fun y : A ↦ x + y) '' ((I ^ n : Ideal A) : Set A) := by
    refine ⟨-i, I ^ n |>.neg_mem hi, ?_⟩
    rw [← hji]
    abel_nf
  exact hsub hplus hj

/-- The limit of the lifts is a lift of the map to the quotient by `J`. -/
private theorem mk_comp_limit_eq {S : Type v} {A : Type w} [CommRing S] [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] {I : Ideal A} (hI : IsAdic I) {J : Ideal A}
    (hJ : IsClosed (J : Set A)) {ψ : S →+* A ⧸ J} (hJC : ∀ (k : ℕ), J ≤ quotientIdeal J I (k + 1))
    {φ : S →+* A}
    (hφC : ∀ (k : ℕ), (Ideal.Quotient.mk (quotientIdeal J I (k + 1))).comp φ =
      (Ideal.Quotient.factor (hJC k)).comp ψ) : (Ideal.Quotient.mk J).comp φ = ψ := by
  ext s
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (ψ s)
  have hdiff : φ s - a ∈ J := by
    apply mem_closed_ideal_of_sup_powers I J hI hJ
    intro k
    have hmemC : φ s - a ∈ quotientIdeal J I (k + 1) := by
      apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem (φ s) a).1
      calc
        Ideal.Quotient.mk (quotientIdeal J I (k + 1)) (φ s) =
            (Ideal.Quotient.factor (hJC k)) (ψ s) := by
              simpa [RingHom.comp_apply] using
                congrArg (fun q : S →+* A ⧸ quotientIdeal J I (k + 1) ↦ q s) (hφC k)
        _ = Ideal.Quotient.mk (quotientIdeal J I (k + 1)) a := by
              rw [← ha]
              simp
    have hle : quotientIdeal J I (k + 1) ≤ J ⊔ I ^ k := by
      dsimp [quotientIdeal]
      exact sup_le le_sup_left
        ((Ideal.pow_le_pow_right (Nat.le_succ k)).trans le_sup_right)
    exact hle hmemC
  calc
    ((Ideal.Quotient.mk J).comp φ) s = Ideal.Quotient.mk J a :=
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem (φ s) a).2 hdiff
    _ = ψ s := ha

/-- The first step of the grid: a lift modulo `gridIdeal J I t 1`. -/
private theorem exists_lift_grid_one
    {R : Type u} {S : Type v} {A : Type w}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (f : R →+* S) (hfs : FormallySmoothTop.{w} f) (I J : Ideal A) (hI : IsAdic I)
    (g : R →+* A) (hg : Continuous g) (ψ : S →+* A ⧸ J) (hψ : Continuous ψ)
    (hψf : ψ.comp f = (Ideal.Quotient.mk J).comp g) (t : ℕ) (ht : 1 ≤ t) (hJI : J ^ t ≤ I) :
    ∃ φ : S →+* A ⧸ gridIdeal J I t 1, Continuous φ ∧
      φ.comp f = (Ideal.Quotient.mk (gridIdeal J I t 1)).comp g ∧
      (Ideal.Quotient.factor (grid_ideal_le_quotient_ideal J I hJI 1)).comp φ =
        (Ideal.Quotient.factor (show J ≤ quotientIdeal J I 1 from le_sup_left)).comp ψ := by
  obtain ⟨φ, hφ, hφf, hφψ⟩ := exists_initial_lift_at_power f hfs I J hI g hg ψ hψ hψf t ht
  have h : J ^ t ⊔ I ≤ gridIdeal J I t 1 := by simp [gridIdeal]
  have hC : J ⊔ I ≤ quotientIdeal J I 1 := by simp [quotientIdeal]
  refine ⟨(Ideal.Quotient.factor h).comp φ,
    (continuous_factor_quotient_adic_discrete _ _ h).comp hφ,
    factor_comp_comp_eq_mk_comp f g _ hφf, ?_⟩
  have := congrArg (Ideal.Quotient.factor hC).comp hφψ
  rwa [← RingHom.comp_assoc, ← RingHom.comp_assoc, Ideal.Quotient.factor_comp,
    Ideal.Quotient.factor_comp, ← Ideal.Quotient.factor_comp h, RingHom.comp_assoc] at this

/-- A compatible sequence of lifts modulo the ideals `gridIdeal J I t (k + 1)`. -/
private theorem exists_seq_lift
    {R : Type u} {S : Type v} {A : Type w}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (f : R →+* S) (hfs : FormallySmoothTop.{w} f) (I J : Ideal A) (hI : IsAdic I)
    (g : R →+* A) (hg : Continuous g) (ψ : S →+* A ⧸ J) (hψ : Continuous ψ)
    (hψf : ψ.comp f = (Ideal.Quotient.mk J).comp g) (t : ℕ) (ht : 1 ≤ t) (hJI : J ^ t ≤ I) :
    ∃ φ : ∀ k, S →+* A ⧸ gridIdeal J I t (k + 1), ∀ k,
      (φ k).comp f = (Ideal.Quotient.mk (gridIdeal J I t (k + 1))).comp g ∧
      (Ideal.Quotient.factor (grid_ideal_le_quotient_ideal J I hJI (k + 1))).comp (φ k) =
        (Ideal.Quotient.factor (show J ≤ quotientIdeal J I (k + 1) from le_sup_left)).comp ψ ∧
      (Ideal.Quotient.factor (grid_ideal_succ_le J I t (k + 1))).comp (φ (k + 1)) = φ k := by
  let D (k : ℕ) := {φ : S →+* A ⧸ gridIdeal J I t (k + 1) // Continuous φ ∧
    φ.comp f = (Ideal.Quotient.mk (gridIdeal J I t (k + 1))).comp g ∧
    (Ideal.Quotient.factor (grid_ideal_le_quotient_ideal J I hJI (k + 1))).comp φ =
      (Ideal.Quotient.factor (show J ≤ quotientIdeal J I (k + 1) from le_sup_left)).comp ψ}
  have step (k : ℕ) (d : D k) : ∃ d' : D (k + 1),
      (Ideal.Quotient.factor (grid_ideal_succ_le J I t (k + 1))).comp d'.1 = d.1 := by
    obtain ⟨φ', h₁, h₂, h₃, h₄⟩ := exists_diagonal_lift f hfs I J hI g hg t (k + 1) (by lia) hJI ψ
      hψ hψf d.1 d.2.1 d.2.2.1 d.2.2.2
    exact ⟨⟨φ', h₁, h₂, h₄⟩, h₃⟩
  choose next hnext using step
  obtain ⟨φ₀, h₀⟩ := exists_lift_grid_one f hfs I J hI g hg ψ hψ hψf t ht hJI
  let d (k : ℕ) : D k := Nat.rec ⟨φ₀, h₀⟩ next k
  exact ⟨fun k ↦ (d k).1, fun k ↦ ⟨(d k).2.2.1, (d k).2.2.2, hnext k (d k)⟩⟩

/-- The limit of a compatible sequence of maps to the quotients by the ideals of the grid. -/
private theorem exists_limit {S : Type v} {A : Type w} [CommRing S] [CommRing A] {I J : Ideal A}
    [IsAdicComplete I A] {t : ℕ} (hI : ∀ k, gridIdeal J I t k ≤ I ^ k)
    (φ : ∀ k, S →+* A ⧸ gridIdeal J I t (k + 1))
    (hφ : ∀ k, (Ideal.Quotient.factor (grid_ideal_succ_le J I t (k + 1))).comp (φ (k + 1)) = φ k) :
    ∃ θ : S →+* A, ∀ k, (Ideal.Quotient.mk (I ^ (k + 1))).comp θ =
      (Ideal.Quotient.factor (hI (k + 1))).comp (φ k) := by
  have ha : StrictMono (fun k : ℕ ↦ k + 1) := strictMono_nat_of_lt_succ fun k ↦ (k + 1).lt_succ_self
  let q (k : ℕ) : S →+* A ⧸ I ^ (k + 1) := (Ideal.Quotient.factor (hI (k + 1))).comp (φ k)
  have hq (k : ℕ) : (Ideal.Quotient.factorPow I (ha.monotone k.le_succ)).comp (q (k + 1)) =
      q k := by
    change (Ideal.Quotient.factor (Ideal.pow_le_pow_right (k + 1).le_succ)).comp
      ((Ideal.Quotient.factor (hI (k + 2))).comp (φ (k + 1))) =
      (Ideal.Quotient.factor (hI (k + 1))).comp (φ k)
    rw [← hφ k, ← RingHom.comp_assoc, ← RingHom.comp_assoc, Ideal.Quotient.factor_comp,
      Ideal.Quotient.factor_comp]
  exact ⟨IsAdicComplete.StrictMono.liftRingHom I ha q fun {k} ↦ hq k, fun k ↦
    IsAdicComplete.StrictMono.mk_comp_liftRingHom I ha q (fun {k} ↦ hq k) (n := k)⟩

/-- For adic topologies, a ring map to `A` is continuous if its composite with `A → A ⧸ J` is and a
positive power of `J` lies in the ideal of definition of `A`. -/
private theorem continuous_of_continuous_mk_comp {S : Type v} {A : Type w} [CommRing S]
    [TopologicalSpace S] [IsTopologicalRing S] [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] {n : Ideal S} (hn : IsAdic n) {I J : Ideal A} (hI : IsAdic I)
    {t : ℕ} (ht : 1 ≤ t) (hJI : J ^ t ≤ I)
    (φ : S →+* A) (hφ : Continuous ((Ideal.Quotient.mk J).comp φ)) : Continuous φ := by
  have hU : IsOpen (Ideal.Quotient.mk J '' (I : Set A)) :=
    QuotientRing.isOpenMap_coe J _ (by simpa using (isAdic_iff.mp hI).1 1)
  obtain ⟨r, hr⟩ := (isAdic_iff.mp hn).2 _
    ((hU.preimage hφ).mem_nhds ⟨0, I.zero_mem, by simp⟩)
  have hmap : Ideal.map φ (n ^ max r 1) ≤ J ⊔ I := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_
    obtain ⟨i, hi, hx⟩ := hr (Ideal.pow_le_pow_right (le_max_left r 1) hx)
    exact Submodule.mem_sup.mpr ⟨φ x - i, (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hx.symm,
      i, hi, sub_add_cancel _ _⟩
  have hmapt : Ideal.map φ (n ^ (max r 1 * t)) ≤ I := by
    rw [pow_mul, Ideal.map_pow]
    exact (Ideal.pow_right_mono hmap t).trans (ideal_sup_pow_le_of_pow_le J I t hJI)
  rw [hn, hI]
  exact (RingHom.continuous_adic_iff φ n I).2 ⟨max r 1 * t,
    by simpa using Nat.mul_le_mul (le_max_right r 1) ht,
    fun x hx ↦ hmapt (Ideal.mem_map_of_mem φ hx)⟩

/-- A formally smooth homomorphism lifts continuously through a closed quotient of an adic
complete ring, provided a positive power of the quotient ideal lies in an ideal of definition. -/
@[stacks 07NJ]
theorem exists_continuous_lift_of_isAdic
    {R : Type u} {S : Type v} {A : Type w}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsLinearTopology R R]
    [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [IsLinearTopology S S]
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (f : R →+* S) (n : Ideal S) (hn : IsAdic n)
    (hf : RingHom.FormallySmoothTop.{w} f)
    (I : Ideal A) (hI : IsAdic I) [IsAdicComplete I A]
    (J : Ideal A) (hJ : IsClosed (J : Set A))
    (t : ℕ) (ht : 1 ≤ t) (hJI : J ^ t ≤ I)
    (g : R →+* A) (hg : Continuous g)
    (ψ : S →+* A ⧸ J) (hψ : Continuous ψ)
    (hcomm : ψ.comp f = (Ideal.Quotient.mk J).comp g) :
    ∃ φ : S →+* A, Continuous φ ∧ φ.comp f = g ∧
      (Ideal.Quotient.mk J).comp φ = ψ := by
  have hle (k : ℕ) : gridIdeal J I t k ≤ I ^ k := sup_le (grid_ideal_power_le J I t k hJI) le_rfl
  obtain ⟨φ', hφ'⟩ := exists_seq_lift f hf I J hI g hg ψ hψ hcomm t ht hJI
  obtain ⟨φ, hφ⟩ := exists_limit hle φ' fun k ↦ (hφ' k).2.2
  have hφJ : (Ideal.Quotient.mk J).comp φ = ψ := by
    refine mk_comp_limit_eq hI hJ (fun k ↦ le_sup_left) fun k ↦ ?_
    rw [← Ideal.Quotient.factor_comp_mk
        (show I ^ (k + 1) ≤ quotientIdeal J I (k + 1) from le_sup_right),
      RingHom.comp_assoc, hφ k, ← RingHom.comp_assoc, Ideal.Quotient.factor_comp]
    exact (hφ' k).2.1
  refine ⟨φ, continuous_of_continuous_mk_comp hn hI ht hJI φ (hφJ ▸ hψ), ?_, hφJ⟩
  refine DFunLike.coe_injective (IsHausdorff.StrictMono.funext' I
    (strictMono_nat_of_lt_succ fun k ↦ (k + 1).lt_succ_self) fun k r ↦ ?_)
  refine DFunLike.congr_fun (f := (Ideal.Quotient.mk (I ^ (k + 1))).comp (φ.comp f))
    (g := (Ideal.Quotient.mk (I ^ (k + 1))).comp g) ?_ r
  rw [← RingHom.comp_assoc, hφ k]
  exact factor_comp_comp_eq_mk_comp f g _ (hφ' k).1

end RingHom.FormallySmoothTop
