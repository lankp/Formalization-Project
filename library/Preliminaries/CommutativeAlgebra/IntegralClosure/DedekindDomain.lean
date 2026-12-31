/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/IntegralClosure/DedekindDomain.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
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
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Localization.AtPrime.Extension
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
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.KrullAkizuki.DominatingDimOne
public import Std.Tactic.BVDecide.Normalize.Prop
public import Preliminaries.CommutativeAlgebra.Ideal.Over.HeightOne

/-!
# The integral closure of a one-dimensional Noetherian domain

## Main results

* `IsIntegralClosure.isDedekindDomain_and_comap_surjective_and_quasiFinite`: the integral closure
  `C` of a Noetherian domain `A` of dimension `≤ 1` in a finite extension of its fraction field is a
  Dedekind domain, quasi-finite over `A`, and `Spec C → Spec A` is surjective.

## References

* [Stacks Project, Tag 09IG](https://stacks.math.columbia.edu/tag/09IG)
-/

@[expose] public section

open scoped nonZeroDivisors TensorProduct

namespace DCAG.IntegralClosure.KrullAkizuki

section CoFG

variable {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]

/-- A co-finitely generated submodule is codisjoint from some finitely generated submodule. -/
private lemma exists_fg_codisjoint {N : Submodule A M} (hN : N.CoFG) :
    ∃ P : Submodule A M, P.FG ∧ Codisjoint P N := by
  classical
  have := hN
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := M ⧸ N)
  choose g hg using N.mkQ_surjective
  refine ⟨Submodule.span A (g '' s), Submodule.fg_span (s.finite_toSet.image g),
    codisjoint_iff.mpr ?_⟩
  have h1 : Submodule.map N.mkQ (Submodule.span A (g '' s)) = ⊤ := by
    rw [Submodule.map_span, Set.image_image]
    simpa [hg] using hs
  have h2 := Submodule.comap_map_eq N.mkQ (Submodule.span A (g '' s))
  rw [h1, Submodule.ker_mkQ, Submodule.comap_top] at h2
  exact h2.symm

/-- If `I M` and `J M` are co-finitely generated in `M`, then so is `I J M`. -/
private lemma cofg_mul_smul_top [IsNoetherianRing A] {I J : Ideal A}
    (hI : (I • (⊤ : Submodule A M)).CoFG) (hJ : (J • (⊤ : Submodule A M)).CoFG) :
    ((I * J) • (⊤ : Submodule A M)).CoFG := by
  obtain ⟨P, hPfg, hP⟩ := exists_fg_codisjoint hI
  obtain ⟨Q, hQfg, hQ⟩ := exists_fg_codisjoint hJ
  refine (hPfg.sup (Submodule.FG.smul (IsNoetherian.noetherian I) hQfg)).cofg_of_codisjoint
    (codisjoint_iff.mpr ?_)
  have key : I • (⊤ : Submodule A M) = I • Q ⊔ (I * J) • (⊤ : Submodule A M) := by
    conv_lhs => rw [← codisjoint_iff.mp hQ]
    rw [Submodule.smul_sup, mul_smul]
  rw [sup_assoc, ← key]
  exact codisjoint_iff.mp hP

/-- If `I M` is co-finitely generated for each `I` in a finite family of ideals, then so is the
product of the family times `M`. -/
private lemma cofg_multisetProd_smul_top [IsNoetherianRing A] {T : Multiset (Ideal A)}
    (h : ∀ I ∈ T, (I • (⊤ : Submodule A M)).CoFG) :
    (T.prod • (⊤ : Submodule A M)).CoFG := by
  induction T using Multiset.induction with
  | empty => simp
  | cons I T ih =>
    rw [Multiset.prod_cons]
    exact cofg_mul_smul_top (h I (T.mem_cons_self I))
      (ih fun J hJ ↦ h J (Multiset.mem_cons_of_mem hJ))

/-- Over a Noetherian ring of dimension at most one, if `M ⧸ 𝔪 M` is finite for every maximal ideal
`𝔪`, then `M ⧸ x M` is finite for every nonzero `x`. -/
private lemma cofg_span_singleton_smul_top [IsNoetherianRing A] [Ring.DimensionLEOne A]
    (h : ∀ m : Ideal A, m.IsMaximal → (m • (⊤ : Submodule A M)).CoFG) {x : A} (hx : x ≠ 0) :
    ((Ideal.span {x} : Ideal A) • (⊤ : Submodule A M)).CoFG := by
  classical
  obtain ⟨n, hn⟩ := Ideal.exists_radical_pow_le_of_fg (Ideal.span {x})
    (IsNoetherian.noetherian _)
  obtain ⟨F, hF⟩ : ∃ F : Finset (Ideal A), ∀ p, p ∈ F ↔ p ∈ (Ideal.span {x}).minimalPrimes :=
    ⟨(Ideal.finite_minimalPrimes_of_isNoetherianRing A (Ideal.span {x})).toFinset,
      fun _ ↦ Set.Finite.mem_toFinset _⟩
  have hmem : ∀ p ∈ (n + 1) • F.val, p ∈ (Ideal.span {x}).minimalPrimes := fun p hp ↦
    (hF p).mp (Finset.mem_val.mp (Multiset.mem_nsmul.mp hp).2)
  have hmax : ∀ p ∈ (n + 1) • F.val, p.IsMaximal := fun p hp ↦ by
    refine Ring.DimensionLEOne.maximalOfPrime (fun h0 ↦ hx ?_) (hmem p hp).1.1
    have hxp := (hmem p hp).1.2
    rw [h0, Ideal.span_le, Set.singleton_subset_iff] at hxp
    simpa using hxp
  have hle : ((n + 1) • F.val).prod ≤ Ideal.span {x} := by
    have h1 : F.val.prod ≤ (Ideal.span {x} : Ideal A).radical := by
      rw [← Ideal.sInf_minimalPrimes]
      exact le_sInf fun q hq ↦ Ideal.le_of_dvd (Multiset.dvd_prod ((hF q).mpr hq))
    calc ((n + 1) • F.val).prod = F.val.prod ^ (n + 1) := Multiset.prod_nsmul _ _
      _ ≤ (Ideal.span {x} : Ideal A).radical ^ (n + 1) := Ideal.pow_right_mono h1 _
      _ ≤ (Ideal.span {x} : Ideal A).radical ^ n := Ideal.pow_le_pow_right (Nat.le_succ n)
      _ ≤ Ideal.span {x} := hn
  exact Submodule.CoFG.of_le (Submodule.smul_mono_left hle)
    (cofg_multisetProd_smul_top fun p hp ↦ h p (hmax p hp))

end CoFG

/-- Let `C` be a domain that is integral over a Noetherian ring `A` of dimension at most one. If
`C ⧸ 𝔪 C` is a finite `A`-module for every maximal ideal `𝔪` of `A`, then `C` is Noetherian. -/
private lemma isNoetherianRing_of_cofg_maximal_smul_top {A : Type*} [CommRing A] [Nontrivial A]
    [IsNoetherianRing A] [Ring.DimensionLEOne A] {C : Type*} [CommRing C] [IsDomain C]
    [Algebra A C] [Algebra.IsIntegral A C]
    (h : ∀ m : Ideal A, m.IsMaximal → (m • (⊤ : Submodule A C)).CoFG) :
    IsNoetherianRing C := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  rcases eq_or_ne I ⊥ with rfl | hI
  · exact Submodule.fg_bot
  obtain ⟨y, hyI, hy0⟩ := I.ne_bot_iff.mp hI
  obtain ⟨x, hxI, hx⟩ := (Submodule.ne_bot_iff _).mp
    (Ideal.under_ne_bot_of_integral_mem hy0 hyI (Algebra.IsIntegral.isIntegral (R := A) y))
  set J : Ideal C := Ideal.span {algebraMap A C x} with hJ
  have hJI : J ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxI)
  have hres : Submodule.restrictScalars A J = (Ideal.span {x} : Ideal A) • (⊤ : Submodule A C) := by
    rw [Ideal.smul_top_eq_map, Ideal.map_span, Set.image_singleton, hJ]
  have : Module.Finite A (C ⧸ Submodule.restrictScalars A J) := by
    rw [hres]
    exact cofg_span_singleton_smul_top h hx
  have : Module.Finite A (C ⧸ J) :=
    Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv A J)
  refine Submodule.fg_of_fg_map_of_fg_inf_ker J.mkQ
    (Submodule.FG.of_restrictScalars A (IsNoetherian.noetherian _)) ?_
  rw [Submodule.ker_mkQ, inf_of_le_right hJI, hJ]
  exact Submodule.fg_span (Set.finite_singleton _)

/-- The generic fibre of the integral closure of a domain in a finite extension of its fraction
field is finite. -/
private lemma finite_fiber_bot (A K L C : Type*) [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra A L] [IsScalarTower A K L]
    [CommRing C] [Algebra A C] [Algebra C L] [IsScalarTower A C L] [IsIntegralClosure C A L] :
    Module.Finite (⊥ : Ideal A).ResidueField ((⊥ : Ideal A).Fiber C) := by
  have : Algebra.QuasiFinite A L := .trans A K L
  have : Module.Finite (⊥ : Ideal A).ResidueField ((⊥ : Ideal A).Fiber L) :=
    Algebra.QuasiFinite.finite_fiber ⊥
  have : Module.Flat A (⊥ : Ideal A).ResidueField := IsLocalization.flat _ A⁰
  refine Module.Finite.of_injective
    (LinearMap.baseChange _ ((Algebra.linearMap C L).restrictScalars A)) ?_
  rw [LinearMap.baseChange_eq_lTensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap _
    (IsIntegralClosure.algebraMap_injective C A L)

/-- If `C ⧸ 𝔪 C` is a finite `A`-module for a maximal ideal `𝔪` of `A`, then so is the fibre of `C`
over `𝔪` as a `κ(𝔪)`-module. -/
private lemma finite_fiber_of_isMaximal (A C : Type*) [CommRing A] [CommRing C] [Algebra A C]
    (m : Ideal A) [m.IsMaximal] [Module.Finite A (C ⧸ m.map (algebraMap A C))] :
    Module.Finite m.ResidueField (m.Fiber C) := by
  let e : m.Fiber C ≃ₐ[A] C ⧸ m.map (algebraMap A C) :=
    (Algebra.TensorProduct.congr (.symm <| .ofBijective _
      (Ideal.bijective_algebraMap_quotient_residueField m)) .refl).trans <|
    (Algebra.TensorProduct.comm _ _ _).trans
    ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot C m).symm.restrictScalars _)
  have : Module.Finite A (m.Fiber C) := .of_surjective e.symm.toLinearMap e.symm.surjective
  exact Module.Finite.of_restrictScalars_finite A m.ResidueField (m.Fiber C)

/-- Let `A` be a Noetherian domain of dimension at most one with fraction field `K`, let `L/K` be a
finite field extension and let `C` be the integral closure of `A` in `L`. Then `C` is a Dedekind
domain, `Spec C → Spec A` is surjective, and `C` is quasi-finite over `A`. See also
[EGA, 0 23.2.7], [EGA, IV 18.9.7.8], [EGA, 0 23.2.6], [EGA, 0 23.2.8], [EGA, IV 9.5.7]. -/
@[stacks 09IG]
theorem _root_.IsIntegralClosure.isDedekindDomain_and_comap_surjective_and_quasiFinite
    (A K L C : Type*) [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.DimensionLEOne A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra A L] [IsScalarTower A K L]
    [CommRing C] [Algebra A C] [Algebra C L] [IsScalarTower A C L] [IsIntegralClosure C A L] :
    IsDedekindDomain C ∧ Function.Surjective (PrimeSpectrum.comap (algebraMap A C)) ∧
      Algebra.QuasiFinite A C := by
  have : IsDomain C :=
    (IsIntegralClosure.equiv A C L (integralClosure A L)).toMulEquiv.isDomain _
  have : IsFractionRing C L := IsIntegralClosure.isFractionRing_of_finite_extension A K L C
  have : Algebra.IsIntegral A C := IsIntegralClosure.isIntegral_algebra A L
  have hAL : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  have : FaithfulSMul A C := (faithfulSMul_iff_algebraMap_injective A C).mpr fun u v huv ↦
    hAL (by rw [IsScalarTower.algebraMap_apply A C L, huv,
      ← IsScalarTower.algebraMap_apply A C L])
  have hfin (m : Ideal A) [m.IsMaximal] : Module.Finite A (C ⧸ m.map (algebraMap A C)) :=
    have := (Ideal.isMaximal_and_finite_primesOver_and_module_finite_quotient A C K L m).2.2.2
    .trans (A ⧸ m) _
  have : IsNoetherianRing C := isNoetherianRing_of_cofg_maximal_smul_top fun m hm ↦ by
    have := hfin m
    rwa [Ideal.smul_top_eq_map]
  have : Ring.DimensionLEOne C := Ring.DimensionLEOne.of_isIntegral A C
  have : IsIntegrallyClosed C := (isIntegrallyClosed_iff L).mpr fun {x} hx ↦
    ⟨IsIntegralClosure.mk' C x (isIntegral_trans (R := A) _ hx),
      IsIntegralClosure.algebraMap_mk' _ _ _⟩
  refine ⟨{ ‹IsNoetherianRing C›, ‹Ring.DimensionLEOne C›, ‹IsIntegrallyClosed C› with },
    Algebra.IsIntegral.comap_surjective A C, ?_⟩
  constructor
  intro P hP
  rcases eq_or_ne P ⊥ with rfl | h0
  · exact finite_fiber_bot A K L C
  · have : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime h0 hP
    have := hfin P
    exact finite_fiber_of_isMaximal A C P

end DCAG.IntegralClosure.KrullAkizuki
