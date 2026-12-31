/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/SpreadingOut/LocalIsomorphism/AwayIsomorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Algebra.Category.Ring.FinitePresentation
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Mon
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
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.WittVector.IsPoly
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
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Isomorphic local rings give isomorphic localizations away from one element

## Main results

* `DCAG.SpreadingOut.LocalIsoSplitting.exists_mem_algHom_localizationAway_of_finitePresentation`:
  for `S` of finite presentation over `R`, every `R`-algebra map from `S` to a localization `Tₘ`
  factors through the localization of `T` away from an element of `M`.
* `exists_notMem_algEquiv_localizationAway_of_isLocalization_atPrime`, in the namespace
  `DCAG.SpreadingOut.LocalIsoSplitting`: if `A` is of finite presentation over `B` and `B_p → A_Q`
  is an isomorphism, then `A_a ≅ B_f` as `B`-algebras for some `f ∉ p` and `a ∉ Q`.
* `Algebra.FinitePresentation.exists_algEquiv_localizationAway_of_algEquiv_atPrime`: if
  `S_q ≅ S'_{q'}` for `S` and `S'` of finite presentation over `R`, then `S_g ≅ S'_{g'}` for some
  `g ∉ q` and `g' ∉ q'`.
-/

@[expose] public section

universe u v v' w w'

open Localization

namespace DCAG.SpreadingOut.LocalIsoSplitting

/-- If `L` is the localization of `A` at `M` and every element of a finitely generated ideal
`I ⊆ A` maps to `0` in `L`, then there is a single `m ∈ M` with `m * x = 0` for all `x ∈ I`. -/
theorem exists_mem_mul_eq_zero_of_fg {A : Type*} [CommRing A] (M : Submonoid A) (L : Type*)
    [CommRing L] [Algebra A L] [IsLocalization M L] {I : Ideal A} (hI : I.FG)
    (hle : I ≤ RingHom.ker (algebraMap A L)) : ∃ m ∈ M, ∀ x ∈ I, m * x = 0 := by
  classical
  obtain ⟨G, hG⟩ := hI
  choose! m hm using fun x (hx : x ∈ G) ↦
    (IsLocalization.map_eq_zero_iff M L x).mp (hle (hG ▸ Ideal.subset_span hx))
  set c : A := ∏ x ∈ G, (m x : A) with hc
  refine ⟨c, Submonoid.prod_mem _ fun x _ ↦ (m x).2, fun x hx ↦ ?_⟩
  have key : I ≤ LinearMap.ker (LinearMap.mulLeft A c) := by
    rw [← hG]
    refine Ideal.span_le.mpr fun y hy ↦ ?_
    have hy0 : c * y = 0 := by
      rw [hc, ← Finset.mul_prod_erase G _ hy, mul_comm ((m y : A)), mul_assoc, hm y hy, mul_zero]
    simpa [LinearMap.mem_ker] using hy0
  exact key hx

/-- Every map from `R[x_1, …, x_n]` to a localization `Tₘ` of `T` factors through the localization
of `T` away from an element of `M`. -/
private theorem exists_mem_mvPolynomial_algHom_localizationAway {R T Tm σ : Type*} [CommRing R]
    [CommRing T] [Algebra R T] (M : Submonoid T) [CommRing Tm] [Algebra T Tm] [IsLocalization M Tm]
    [Algebra R Tm] [IsScalarTower R T Tm] [Finite σ] (ρ : MvPolynomial σ R →ₐ[R] Tm) :
    ∃ b ∈ M, ∃ ψ : MvPolynomial σ R →ₐ[R] Localization.Away b,
      ∀ f : Localization.Away b →ₐ[T] Tm, (f.restrictScalars R).comp ψ = ρ := by
  have := Fintype.ofFinite σ
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples M Finset.univ fun i ↦ ρ (.X i)
  choose c hc using fun i ↦ hb i (Finset.mem_univ i)
  refine ⟨b, b.2, MvPolynomial.aeval fun i ↦
    IsLocalization.mk' (Localization.Away b.1) (c i) ⟨b.1, Submonoid.mem_powers _⟩, fun f ↦ ?_⟩
  refine MvPolynomial.algHom_ext fun i ↦ (IsLocalization.map_units Tm b).mul_right_cancel ?_
  rw [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.restrictScalars_apply, ← f.commutes b,
    ← map_mul, IsLocalization.mk'_spec (M := .powers b.1) _ (c i) ⟨b.1, _⟩, f.commutes, hc,
    f.commutes, Algebra.smul_def, mul_comm]

/-- Let `S` be an `R`-algebra of finite presentation, let `T` be an `R`-algebra and let `Tₘ` be
the localization of `T` at a submonoid `M`. Every `R`-algebra map `S → Tₘ` factors through the
localization of `T` away from a single element `t ∈ M`, compatibly with `T → Tₘ`. -/
theorem exists_mem_algHom_localizationAway_of_finitePresentation {R : Type*} [CommRing R]
    {S : Type*} [CommRing S] [Algebra R S] [Algebra.FinitePresentation R S] {T : Type*}
    [CommRing T] [Algebra R T] {M : Submonoid T} {Tm : Type*} [CommRing Tm] [Algebra T Tm]
    [IsLocalization M Tm] [Algebra R Tm] [IsScalarTower R T Tm] (φ : S →ₐ[R] Tm) :
    ∃ t ∈ M,
      ∃ (ψ : S →ₐ[R] Localization.Away t) (f : Localization.Away t →ₐ[R] Tm),
        (∀ x : T, f (algebraMap T (Localization.Away t) x) = algebraMap T Tm x) ∧
          f.comp ψ = φ := by
  obtain ⟨n, π, hπ, hfg⟩ := Algebra.FinitePresentation.out (R := R) (A := S)
  obtain ⟨b, hb, ψ₁, h₁⟩ := exists_mem_mvPolynomial_algHom_localizationAway M (φ.comp π)
  let f₁ : Localization.Away b →ₐ[T] Tm :=
    IsLocalization.Away.liftAlgHom b (f := Algebra.ofId T Tm) (IsLocalization.map_units Tm ⟨b, hb⟩)
  let : Algebra (Localization.Away b) Tm := f₁.toRingHom.toAlgebra
  have : IsScalarTower T (Localization.Away b) Tm := .of_algebraMap_eq fun x ↦ (f₁.commutes x).symm
  have : IsLocalization (M.map (algebraMap T (Localization.Away b))) Tm :=
    IsLocalization.isLocalization_of_submonoid_le _ Tm (.powers b) M (Submonoid.powers_le.mpr hb)
  obtain ⟨_, ⟨m, hm, rfl⟩, h⟩ := exists_mem_mul_eq_zero_of_fg
    (M.map (algebraMap T (Localization.Away b))) Tm (hfg.map ψ₁.toRingHom)
    (Ideal.map_le_iff_le_comap.mpr fun x hx ↦
      (DFunLike.congr_fun (h₁ f₁) x).trans ((congrArg φ hx).trans (map_zero φ)))
  let h' : Localization.Away b →ₐ[T] Localization.Away (b * m) :=
    IsLocalization.Away.liftAlgHom b (f := Algebra.ofId T _)
      (IsLocalization.Away.isUnit_of_dvd (b * m) (dvd_mul_right b m))
  let f₂ : Localization.Away (b * m) →ₐ[T] Tm :=
    IsLocalization.Away.liftAlgHom (b * m) (f := Algebra.ofId T Tm)
      (IsLocalization.map_units Tm ⟨b * m, M.mul_mem hb hm⟩)
  have hker : RingHom.ker π.toRingHom ≤ RingHom.ker ((h'.restrictScalars R).comp ψ₁).toRingHom := by
    intro x hx
    have hu : IsUnit (algebraMap T (Localization.Away (b * m)) m) :=
      IsLocalization.Away.isUnit_of_dvd (b * m) (dvd_mul_left m b)
    refine hu.mul_right_eq_zero.mp ?_
    change _ * h' (ψ₁ x) = 0
    rw [← h'.commutes, ← map_mul]
    exact (congrArg h' (h _ (Ideal.mem_map_of_mem ψ₁.toRingHom hx))).trans (map_zero h')
  refine ⟨b * m, M.mul_mem hb hm, .liftOfSurjective π hπ _ hker, f₂.restrictScalars R,
    f₂.commutes, ?_⟩
  rw [← AlgHom.cancel_right hπ, AlgHom.comp_assoc, AlgHom.liftOfSurjective_comp]
  exact h₁ (f₂.comp h')

/-- Let `T` be the localization of `S'` away from an element, `Q` a prime of `T` and `a ∉ Q`. Then
the localization of `T` away from `a` is the localization of `S'` away from an element that is not
in the contraction of `Q`. -/
theorem exists_notMem_comap_isLocalization_away {S' : Type v'} [CommRing S'] {T : Type w}
    [CommRing T] [Algebra S' T] (g' : S') [IsLocalization.Away g' T] (Q : Ideal T) [hQ : Q.IsPrime]
    {a : T} (ha : a ∉ Q) :
    ∃ r ∉ Q.comap (algebraMap S' T), IsLocalization.Away r (Localization.Away a) := by
  obtain ⟨⟨x, m⟩, hx⟩ := IsLocalization.surj (M := Submonoid.powers g') (S := T) a
  have hassoc : Associated a (algebraMap S' T x) :=
    ⟨(IsLocalization.map_units T m).unit, by
      rw [IsUnit.unit_spec]; exact hx⟩
  have : IsLocalization.Away (algebraMap S' T x) (Localization.Away a) :=
    IsLocalization.Away.of_associated hassoc
  refine ⟨g' * x, ?_, IsLocalization.Away.mul' T (Localization.Away a) g' x⟩
  have hg'Q : algebraMap S' T g' ∉ Q :=
    Q.notMem_of_isUnit (IsLocalization.Away.algebraMap_isUnit g')
  have hxQ : algebraMap S' T x ∉ Q := by
    obtain ⟨u, hu⟩ := hassoc
    rw [← hu]
    exact fun hmem ↦ (hQ.mem_or_mem hmem).elim ha (Q.notMem_of_isUnit u.isUnit)
  exact fun hmem ↦ (hQ.mem_or_mem (by rwa [Ideal.mem_comap, map_mul] at hmem)).elim hg'Q hxQ

/-- If `L` is the localization of `S` at a prime `q` and `T` is the localization of `S` at a
submonoid `M₀` disjoint from `q`, sitting between `S` and `L`, then `L` is the localization of `T`
at the prime `qT`. -/
theorem isLocalization_atPrime_map {S : Type*} [CommRing S] (M₀ : Submonoid S) (T : Type*)
    [CommRing T] [Algebra S T] [IsLocalization M₀ T] (L : Type*) [CommRing L] [Algebra S L]
    [Algebra T L] [IsScalarTower S T L] (q : Ideal S) [q.IsPrime] [IsLocalization.AtPrime L q]
    (hdisj : Disjoint (M₀ : Set S) (q : Set S)) [hQ : (q.map (algebraMap S T)).IsPrime] :
    IsLocalization.AtPrime L (q.map (algebraMap S T)) := by
  have hcomap : (q.map (algebraMap S T)).comap (algebraMap S T) = q :=
    IsLocalization.under_map_of_isPrime_disjoint M₀ T ‹q.IsPrime› hdisj
  have hnotMem : ∀ x : S, x ∉ q → algebraMap S T x ∉ q.map (algebraMap S T) := fun x hx hmem ↦
    hx (hcomap ▸ Ideal.mem_comap.mpr hmem)
  have : IsLocalization (q.primeCompl.map (algebraMap S T)) L :=
    IsLocalization.isLocalization_of_submonoid_le T L M₀ q.primeCompl fun x hx ↦
      Set.disjoint_left.mp hdisj hx
  refine
    IsLocalization.isLocalization_of_is_exists_mul_mem L (q.primeCompl.map (algebraMap S T))
      (q.map (algebraMap S T)).primeCompl (fun x hx ↦ ?_) fun x ↦ ?_
  · obtain ⟨y, hy, rfl⟩ := hx
    exact hnotMem y hy
  · obtain ⟨⟨y, d⟩, hy⟩ := IsLocalization.surj M₀ (x : T)
    refine ⟨algebraMap S T (d : S), ?_⟩
    rw [mul_comm, hy]
    refine ⟨y, fun hyq ↦ ?_, rfl⟩
    rcases hQ.mem_or_mem (hy ▸ Ideal.mem_map_of_mem _ hyq) with hmem | hmem
    · exact x.2 hmem
    · exact hnotMem d (Set.disjoint_left.mp hdisj d.2) hmem

/-- Let `σ : A → C` be a retraction of the structure map of a `C`-algebra `A` of finite
presentation, and let `L` be the localization of `A` at `M`. If `ker σ` maps to `0` in `L`, then
`A_s ≅ C_{σ(s)}` for some `s ∈ M`. -/
private theorem exists_mem_awayMap_bijective {C A L : Type*} [CommRing C] [CommRing A] [Algebra C A]
    [Algebra.FinitePresentation C A] (M : Submonoid A) [CommRing L] [Algebra A L]
    [IsLocalization M L] (σ : A →ₐ[C] C)
    (h : RingHom.ker σ.toRingHom ≤ RingHom.ker (algebraMap A L)) :
    ∃ s ∈ M, Function.Bijective (Localization.awayMap σ.toRingHom s) := by
  have hσ (y : C) : σ (algebraMap C A y) = y := σ.commutes y
  obtain ⟨s, hs, h⟩ := exists_mem_mul_eq_zero_of_fg M L
    (Algebra.FinitePresentation.ker_fG_of_surjective σ fun y ↦ ⟨_, hσ y⟩) h
  refine ⟨s, hs, (Localization.awayMap_injective_iff ..).mpr fun x hx ↦ ⟨1, ?_⟩,
    (Localization.awayMap_surjective_iff ..).mpr fun y ↦ ⟨algebraMap C A y, 0, ?_⟩⟩
  · rw [pow_one, h x hx]
  · rw [pow_zero, one_mul]
    exact hσ y

/-- The canonical map `B_f → A_f` is compatible with the structure maps from `B`. -/
private theorem isScalarTower_awayMap {B A : Type*} [CommRing B] [CommRing A] [Algebra B A]
    (f : B) :
    letI := (Localization.awayMap (algebraMap B A) f).toAlgebra
    IsScalarTower B (Localization.Away f) (Localization.Away (algebraMap B A f)) :=
  letI := (Localization.awayMap (algebraMap B A) f).toAlgebra
  .of_algebraMap_eq fun x ↦ by
    change _ = Localization.awayMap (algebraMap B A) f (algebraMap B _ x)
    exact (IsScalarTower.algebraMap_apply B A _ x).trans (IsLocalization.map_eq _ _).symm

/-- A map of `B`-algebras `σ : A → B_f` extends to a retraction of `B_f → A_f`. -/
private theorem exists_retraction_awayMap {B A : Type*} [CommRing B] [CommRing A] [Algebra B A]
    (f : B) (σ : A →ₐ[B] Localization.Away f) :
    letI := (Localization.awayMap (algebraMap B A) f).toAlgebra
    ∃ σ' : Localization.Away (algebraMap B A f) →ₐ[Localization.Away f] Localization.Away f,
      ∀ x, σ' (algebraMap A _ x) = σ x := by
  let := (Localization.awayMap (algebraMap B A) f).toAlgebra
  have := isScalarTower_awayMap (A := A) f
  have hu : IsUnit (σ.toRingHom (algebraMap B A f)) :=
    (σ.commutes f).symm ▸ IsLocalization.Away.algebraMap_isUnit f
  let σ₀ : Localization.Away (algebraMap B A f) →ₐ[B] Localization.Away f :=
    IsLocalization.Away.liftAlgHom (algebraMap B A f) (f := σ) hu
  have := IsLocalization.algHom_subsingleton (R := B) (S := Localization.Away f)
    (P := Localization.Away f) (.powers f)
  exact ⟨{ σ₀.toRingHom with
    commutes' := DFunLike.congr_fun (Subsingleton.elim (σ₀.comp (IsScalarTower.toAlgHom B _ _))
      (AlgHom.id B (Localization.Away f))) }, fun x ↦ IsLocalization.Away.lift_eq _ hu x⟩

/-- Let `L` be both the localization of `B` at `p` and that of the `B`-algebra `A` at `Q`. Then the
image in `A` of an element outside `p` lies outside `Q`. -/
private theorem algebraMap_notMem_of_isLocalization_atPrime {B A : Type*} [CommRing B] [CommRing A]
    [Algebra B A] (p : Ideal B) [p.IsPrime] (Q : Ideal A) [Q.IsPrime] (L : Type*) [CommRing L]
    [Algebra B L] [Algebra A L] [IsScalarTower B A L] [IsLocalization.AtPrime L p]
    [IsLocalization.AtPrime L Q] {f : B} (hf : f ∉ p) : algebraMap B A f ∉ Q := fun h ↦
  (IsLocalization.AtPrime.to_map_mem_maximal_iff L p f).not.mpr hf <|
    IsScalarTower.algebraMap_apply B A L f ▸
      (IsLocalization.AtPrime.to_map_mem_maximal_iff L Q _).mpr h

/-- Let `L` be the localization of `B` at `p` and a `B_f`-algebra. If the image in `L` of `a ∈ B_f`
is a unit, then `(B_f)_a = B_r` for some `r ∉ p`. -/
private theorem exists_notMem_isLocalization_away_of_isLocalization_atPrime {B L : Type*}
    [CommRing B] [CommRing L] [IsLocalRing L] [Algebra B L] (f : B)
    [Algebra (Localization.Away f) L] [IsScalarTower B (Localization.Away f) L] (p : Ideal B)
    [p.IsPrime] [IsLocalization.AtPrime L p] {a : Localization.Away f}
    (ha : algebraMap _ L a ∉ IsLocalRing.maximalIdeal L) :
    ∃ r ∉ p, IsLocalization.Away r (Localization.Away a) := by
  obtain ⟨r, hr, h⟩ := exists_notMem_comap_isLocalization_away f
    ((IsLocalRing.maximalIdeal L).comap (algebraMap (Localization.Away f) L)) ha
  rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq, ← Ideal.under_def,
    IsLocalization.AtPrime.under_maximalIdeal L p] at hr
  exact ⟨r, hr, h⟩

/-- Let `τ : A_f → B_f` be a map of `B`-algebras that becomes bijective away from `s ∈ A`, and let
`B_r` be the localization of `B_f` away from `τ(s)`. Then `A_{f s} ≅ B_r`. -/
private theorem nonempty_algEquiv_localizationAway {B A : Type*} [CommRing B] [CommRing A]
    [Algebra B A] (f : B) (τ : Localization.Away (algebraMap B A f) →ₐ[B] Localization.Away f)
    (s : A) (hτ : Function.Bijective (Localization.awayMap τ.toRingHom (algebraMap A _ s))) (r : B)
    [IsLocalization.Away r (Localization.Away (τ (algebraMap A _ s)))] :
    Nonempty (Localization.Away (algebraMap B A f * s) ≃ₐ[B] Localization.Away r) := by
  have : IsLocalization.Away (algebraMap B A f * s)
      (Localization.Away (algebraMap A (Localization.Away (algebraMap B A f)) s)) :=
    IsLocalization.Away.mul' (Localization.Away (algebraMap B A f)) _ _ s
  exact ⟨((IsLocalization.algEquiv (.powers (algebraMap B A f * s))
    (Localization.Away (algebraMap B A f * s))
      (Localization.Away (algebraMap A (Localization.Away (algebraMap B A f)) s))).restrictScalars
        B).trans ((AlgEquiv.ofBijective (Localization.awayMapₐ τ _) hτ).trans
          (IsLocalization.algEquiv (.powers r) _ _))⟩

/-- Let `A` be a `B`-algebra of finite presentation and let `L` be both the localization of `B` at a
prime `p` and the localization of `A` at a prime `Q`. Then `A_a ≅ B_f` as `B`-algebras for some
`f ∉ p` and `a ∉ Q`. -/
theorem exists_notMem_algEquiv_localizationAway_of_isLocalization_atPrime
    {B : Type u} [CommRing B] {A : Type v} [CommRing A] [Algebra B A]
    [Algebra.FinitePresentation B A]
    {L : Type w} [CommRing L] [Algebra B L] [Algebra A L] [IsScalarTower B A L] (p : Ideal B)
    [p.IsPrime] [IsLocalization.AtPrime L p] (Q : Ideal A) [Q.IsPrime]
    [IsLocalization.AtPrime L Q] :
    ∃ f ∉ p, ∃ a ∉ Q, Nonempty (Localization.Away a ≃ₐ[B] Localization.Away f) := by
  have : IsLocalRing L := IsLocalization.AtPrime.isLocalRing L p
  obtain ⟨f, hf, σ, l, hl, hσ⟩ := exists_mem_algHom_localizationAway_of_finitePresentation
    (R := B) (S := A) (T := B) (M := p.primeCompl) (Tm := L) (IsScalarTower.toAlgHom B A L)
  set C := Localization.Away f; set u := algebraMap B A f
  have hu : u ∉ Q := algebraMap_notMem_of_isLocalization_atPrime p Q L hf
  let A' := Localization.Away u
  let : Algebra C A' := (Localization.awayMap (algebraMap B A) f).toAlgebra
  have : IsScalarTower B C A' := isScalarTower_awayMap f
  have : Algebra.FinitePresentation C A' := .of_restrict_scalars_finitePresentation B C A'
  let : Algebra A C := σ.toRingHom.toAlgebra
  have : IsScalarTower B A C := .of_algebraMap_eq fun x ↦ (σ.commutes x).symm
  let : Algebra C L := l.toRingHom.toAlgebra
  have : IsScalarTower B C L := .of_algebraMap_eq fun x ↦ (hl x).symm
  have : IsScalarTower A C L := .of_algebraMap_eq fun x ↦ (DFunLike.congr_fun hσ x).symm
  obtain ⟨σ', hσ'⟩ := exists_retraction_awayMap f σ
  let : Algebra A' L := ((algebraMap C L).comp σ'.toRingHom).toAlgebra
  have : IsScalarTower A A' L := .of_algebraMap_eq fun x ↦
    (IsScalarTower.algebraMap_apply A C L x).trans (congrArg (algebraMap C L) (hσ' x).symm)
  have := IsLocalization.isLocalization_of_submonoid_le A' L (.powers u) Q.primeCompl
    (Submonoid.powers_le.mpr hu)
  obtain ⟨_, ⟨s, hs, rfl⟩, hbij⟩ := exists_mem_awayMap_bijective
    (L := L) (Q.primeCompl.map (algebraMap A A')) σ' fun x hx ↦
      (congrArg (algebraMap C L) hx).trans (map_zero _)
  obtain ⟨r, hr, _⟩ := exists_notMem_isLocalization_away_of_isLocalization_atPrime (L := L) f p
    (a := σ' (algebraMap A A' s)) fun h ↦
      (IsLocalization.AtPrime.to_map_mem_maximal_iff L Q s).not.mpr hs <|
        IsScalarTower.algebraMap_apply A A' L s ▸ h
  have : IsLocalization.Away r (Localization.Away (σ'.restrictScalars B (algebraMap A A' s))) := ‹_›
  exact ⟨r, hr, u * s, fun h ↦ (‹Q.IsPrime›.mem_or_mem h).elim hu hs,
    nonempty_algEquiv_localizationAway f (σ'.restrictScalars B) s hbij r⟩

/-- Let `S` and `S'` be `R`-algebras of finite presentation and `q ⊆ S`, `q' ⊆ S'` primes. If
`S_q ≅ S'_{q'}` as `R`-algebras, then `S_g ≅ S'_{g'}` as `R`-algebras for some `g ∉ q` and
`g' ∉ q'`. -/
theorem
    _root_.Algebra.FinitePresentation.exists_algEquiv_localizationAway_of_algEquiv_atPrime
      {R : Type u} [CommRing R]
    {S : Type v} [CommRing S] [Algebra R S] [Algebra.FinitePresentation R S] {S' : Type v'}
    [CommRing S'] [Algebra R S'] [Algebra.FinitePresentation R S'] (q : Ideal S) [q.IsPrime]
    (q' : Ideal S') [q'.IsPrime] (Sq : Type w) [CommRing Sq] [Algebra S Sq]
    [IsLocalization.AtPrime Sq q] [Algebra R Sq] [IsScalarTower R S Sq] (Sq' : Type w')
    [CommRing Sq'] [Algebra S' Sq'] [IsLocalization.AtPrime Sq' q'] [Algebra R Sq']
    [IsScalarTower R S' Sq'] (e : Sq ≃ₐ[R] Sq') :
    ∃ g ∉ q, ∃ g' ∉ q', Nonempty (Localization.Away g ≃ₐ[R] Localization.Away g') := by
  obtain ⟨g', hg', ψ, l, hl, h⟩ := exists_mem_algHom_localizationAway_of_finitePresentation
    (M := q'.primeCompl) (Tm := Sq') (e.toAlgHom.comp (IsScalarTower.toAlgHom R S Sq))
  set T := Localization.Away g'
  let : Algebra S T := ψ.toRingHom.toAlgebra
  have : IsScalarTower R S T := .of_algebraMap_eq fun x ↦ (ψ.commutes x).symm
  have : Algebra.FinitePresentation S T := .of_restrict_scalars_finitePresentation R S T
  let : Algebra S Sq' := (e.toRingEquiv.toRingHom.comp (algebraMap S Sq)).toAlgebra
  have : IsLocalization.AtPrime Sq' q :=
    (IsLocalization.isLocalization_iff_of_ringEquiv (M := q.primeCompl) (S := Sq) e.toRingEquiv).mp
      inferInstance
  let : Algebra T Sq' := l.toRingHom.toAlgebra
  have : IsScalarTower S' T Sq' := .of_algebraMap_eq fun x ↦ (hl x).symm
  have : IsScalarTower S T Sq' := .of_algebraMap_eq fun x ↦ (DFunLike.congr_fun h x).symm
  have hdisj : Disjoint (Submonoid.powers g' : Set S') (q' : Set S') :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime (I := q') g').mpr hg'
  have : (q'.map (algebraMap S' T)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (.powers g') T q' ‹_› hdisj
  have : IsLocalization.AtPrime Sq' (q'.map (algebraMap S' T)) :=
    isLocalization_atPrime_map (.powers g') T Sq' q' hdisj
  obtain ⟨f, hf, a, ha, ⟨e₁⟩⟩ :=
    exists_notMem_algEquiv_localizationAway_of_isLocalization_atPrime (L := Sq') q
      (q'.map (algebraMap S' T))
  obtain ⟨r, hr, _⟩ := exists_notMem_comap_isLocalization_away g' _ ha
  have hq' : (q'.map (algebraMap S' T)).comap (algebraMap S' T) = q' :=
    IsLocalization.under_map_of_isPrime_disjoint (.powers g') T ‹_› hdisj
  exact ⟨f, hf, r, hq' ▸ hr, ⟨(e₁.restrictScalars R).symm.trans
    ((IsLocalization.algEquiv (.powers r) (Localization.Away a)
      (Localization.Away r)).restrictScalars R)⟩⟩

end DCAG.SpreadingOut.LocalIsoSplitting
