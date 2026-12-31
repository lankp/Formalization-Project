/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.MorphismsOfSchemes.RegularCodimensionOne
public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Discrepancy.StrictNormalCrossings
public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Pairs.Basic
public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.RationalSection.Basic
public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.RationalSection.Existence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineChartStalkRings
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.StalkLocalizationCriterion
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DualizingComplexCompleteLocalRing
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CommutativeAlgebra.MvPowerSeries.AdicTopology
public import Preliminaries.CommutativeAlgebra.MvPowerSeries.RegularLocal
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.ParameterProduct
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MonoHomologyProjection
public import Preliminaries.Topology.Specialization.Lifting
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.Descent.SchemeProperty.Regular
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.Divisors.RatCartier.Regular
public import SchemeTheory.Divisors.StrictNormalCrossings.Affine
public import SchemeTheory.Divisors.StrictNormalCrossings.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.EtaleCohomology.Curves.GenericFibreStalk
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization

/-!
# Example: two curves which cross normally

The spectrum of $k[[x, y]]$ is a regular excellent surface, and the curves $x = 0$ and $y = 0$ on it
cross normally.  With coefficients less than one they form a klt pair with it.

## Main results

* `DCAG.Examples.hasStrictNormalCrossingsSupport_pair`: the curves of a regular system of
  parameters of a regular local ring of dimension two have strict normal crossings support.
* `DCAG.Examples.isKltPair_powerSeries`: the klt pair.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.13 (2).

## Tags

strict normal crossings, klt pair, power series
-/

@[expose] public section

open CategoryTheory IsLocalRing Order AlgebraicGeometry TopologicalSpace
open DCAG.Duality AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace DCAG.Examples

variable {R : CommRingCat.{u}}

variable [IsRegularLocalRing R] {x y : R}

/-- A prime element of a regular local ring defines a point of codimension one. -/
private theorem coheight_eq_one_of_prime {t : Spec R} {a : R} (ha : Prime a)
    (h : t.asIdeal = Ideal.span {a}) : coheight t = 1 := by
  have := IsRegularLocalRing.isDomain R
  rw [← idealHeight_eq_coheight, h, Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero ha.ne_zero) ha.not_isUnit]

omit [IsRegularLocalRing R] in
/-- Generators of a prime ideal, as many as its height, are a regular system of parameters of the
local ring. -/
private theorem isRegularSystemOfParametersList_map (z : Spec R) {as : List R}
    (h1 : Ideal.ofList as = z.asIdeal) (h2 : z.asIdeal.height = as.length) :
    IsRegularSystemOfParametersList (as.map (AlgebraicGeometry.specGermRingHom R z)) := by
  let := (AlgebraicGeometry.specGermRingHom R z).toAlgebra
  have := isLocalization_atPrime_specGermRingHom R z
  refine ⟨?_, ?_⟩
  · rw [← Ideal.map_ofList, h1]
    exact IsLocalization.AtPrime.map_eq_maximalIdeal z.asIdeal _
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height z.asIdeal, h2, List.length_map]
    exact WithBot.coe_natCast _

/-- The components in `T` through `z` are given by different members of a regular system of
parameters of the local ring. -/
private def CrossAt (T : Set (Spec R)) (z : Spec R) : Prop :=
  ∃ (rs : List ((Spec R).presheaf.stalk z)) (e : {t : T // t.1 ⤳ z} ↪ Fin rs.length),
    IsRegularSystemOfParametersList rs ∧ ∀ t : {t : T // t.1 ⤳ z},
      IdealSheafData.stalk (vanishingIdeal ⟨closure {t.1.1}, isClosed_closure⟩) z =
        Ideal.span {rs.get (e t)}

/-- The two curves cross normally at the closed point. -/
private lemma crossAt_of_eq_maximalIdeal (h : IsRegularSystemOfParametersList [x, y])
    (hm : (maximalIdeal R).height = 2) {p q z : Spec R} (hp : p.asIdeal = Ideal.span {x})
    (hq : q.asIdeal = Ideal.span {y}) (hz : z.asIdeal = maximalIdeal R) : CrossAt {p, q} z := by
  classical
  refine ⟨_, ⟨fun t ↦ if t.1.1 = p then ⟨0, by simp⟩ else ⟨1, by simp⟩, ?_⟩,
    isRegularSystemOfParametersList_map z (h.1.trans hz.symm) (by simp [hz, hm]), ?_⟩
  · rintro ⟨⟨s, hs⟩, _⟩ ⟨⟨s', hs'⟩, _⟩ hss
    refine Subtype.ext (Subtype.ext ?_)
    by_cases h₁ : s = p <;> by_cases h₂ : s' = p
    · exact h₁.trans h₂.symm
    · simp [h₁, h₂] at hss
    · simp [h₁, h₂] at hss
    · exact (hs.resolve_left h₁).trans (hs'.resolve_left h₂).symm
  · rintro ⟨⟨s, hs⟩, hsz⟩
    rw [stalk_vanishingIdeal_closure_eq_map]
    obtain rfl | hsp := eq_or_ne s p
    · simp [hp, Ideal.map_span]
    · obtain rfl := hs.resolve_left hsp
      simp [hq, hsp, Ideal.map_span]

/-- Curves which are each given by one equation cross normally at the points of codimension at most
one. -/
private lemma crossAt_of_coheight_le_one (hR : IsRegular (Spec R)) {T : Set (Spec R)}
    (h1 : ∀ t ∈ T, coheight t = 1) (hT : ∀ t ∈ T, ∃ a, t.asIdeal = Ideal.span {a}) {z : Spec R}
    (hz1 : coheight z ≤ 1) : CrossAt T z := by
  by_cases hz : ∃ t ∈ T, t ⤳ z
  · obtain ⟨t, ht, htz⟩ := hz
    have H {s : Spec R} (hs : s ∈ T) (hsz : s ⤳ z) : s = z :=
      eq_of_specializes_of_coheight_le_one hsz (h1 s hs).ge hz1
    obtain rfl := H ht htz
    obtain ⟨a, ha⟩ := hT t ht
    refine ⟨_, ⟨fun _ ↦ ⟨0, by simp⟩, fun s s' _ ↦ Subtype.ext (Subtype.ext
      ((H s.1.2 s.2).trans (H s'.1.2 s'.2).symm))⟩, isRegularSystemOfParametersList_map t
        (as := [a]) (by simp [ha]) ((idealHeight_eq_coheight _ t).trans (h1 t ht)), ?_⟩
    rintro ⟨⟨s, hs⟩, hsz⟩
    obtain rfl := H hs hsz
    rw [stalk_vanishingIdeal_closure_eq_map]
    simp [ha, Ideal.map_span]
  · obtain ⟨rs, hrs⟩ := (isRegularLocalRing_iff_hasRegularSystemOfParameters
      (R := (Spec R).presheaf.stalk z)).1 (hR.isRegularLocalRing_stalk z)
    exact ⟨rs, ⟨fun t ↦ (hz ⟨_, t.1.2, t.2⟩).elim, fun t ↦ (hz ⟨_, t.1.2, t.2⟩).elim⟩, hrs,
      fun t ↦ (hz ⟨_, t.1.2, t.2⟩).elim⟩

/-- **Two components which cross normally.**  Let `x`, `y` be a regular system of parameters of a
regular local ring of dimension two.  Then the union of the two curves $x = 0$ and $y = 0$ has
strict normal crossings support. -/
theorem hasStrictNormalCrossingsSupport_pair (hR : IsRegular (Spec R))
    [IsNoetherian (Spec R)]
    (h : IsRegularSystemOfParametersList [x, y]) {p q : Spec R}
    (hp : p.asIdeal = Ideal.span {x}) (hq : q.asIdeal = Ideal.span {y}) {Z : Closeds (Spec R)}
    (hZ : (Z : Set (Spec R)) = closure {p} ∪ closure {q}) :
    HasStrictNormalCrossingsSupport Z := by
  have := IsRegularLocalRing.isDomain R
  have hx : Prime x := h.prime_get ⟨0, by simp⟩
  have hy : Prime y := h.prime_get ⟨1, by simp⟩
  have h1 : ∀ t ∈ ({p, q} : Set (Spec R)), coheight t = 1 := by
    rintro t (rfl | rfl)
    exacts [coheight_eq_one_of_prime hx hp, coheight_eq_one_of_prime hy hq]
  refine (hasStrictNormalCrossingsSupport_iff (T := {p, q}) hR h1 (by simpa using hZ)).2
    fun (z : Spec R) ↦ ?_
  have hm : (maximalIdeal R).height = 2 := by
    have := h.2
    rw [← maximalIdeal_height_eq_ringKrullDim] at this
    exact_mod_cast this
  by_cases hxy : p ⤳ z ∧ q ⤳ z
  · refine crossAt_of_eq_maximalIdeal h hm hp hq ((le_maximalIdeal z.isPrime.ne_top).antisymm ?_)
    rw [← h.1, Ideal.ofList_cons, Ideal.ofList_singleton, ← hp, ← hq]
    exact sup_le ((PrimeSpectrum.le_iff_specializes _ _).2 hxy.1)
      ((PrimeSpectrum.le_iff_specializes _ _).2 hxy.2)
  have hz1 : coheight z ≤ 1 := by
    rw [← idealHeight_eq_coheight, ← ENat.lt_add_one_iff ENat.one_ne_top, one_add_one_eq_two, ← hm]
    refine Ideal.height_strict_mono_of_isPrime ((le_maximalIdeal z.isPrime.ne_top).lt_of_ne ?_)
    intro hz
    have H {t : Spec R} : t ⤳ z := (PrimeSpectrum.le_iff_specializes t z).1
      (show t.asIdeal ≤ z.asIdeal from hz ▸ le_maximalIdeal t.isPrime.ne_top)
    exact hxy ⟨H, H⟩
  refine crossAt_of_coheight_le_one hR h1 ?_ hz1
  rintro t (rfl | rfl)
  exacts [⟨x, hp⟩, ⟨y, hq⟩]

section PowerSeries

variable (k : Type u) [Field k]

/-- The variables are a regular system of parameters of $k[[x, y]]$. -/
theorem isRegularSystemOfParametersList_X :
    haveI := isRegularLocalRing_mvPowerSeries k 2
    IsRegularSystemOfParametersList
      [(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k), MvPowerSeries.X 1] := by
  have := isRegularLocalRing_mvPowerSeries k 2
  have hm : Ideal.ofList [(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k), MvPowerSeries.X 1] =
      maximalIdeal (MvPowerSeries (Fin 2) k) := by
    rw [MvPowerSeries.maximalIdeal_eq_span_range_X, Ideal.ofList]
    congr 1
    ext f
    simp [Fin.exists_fin_two, eq_comm]
  have h2 : {f | f ∈ [(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k), MvPowerSeries.X 1]} =
      {MvPowerSeries.X 0, MvPowerSeries.X 1} := by
    ext
    simp
  refine ⟨hm, le_antisymm ?_ ?_⟩
  · rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, ← hm]
    exact_mod_cast (Submodule.spanFinrank_span_le_ncard_of_finite (List.finite_toSet _)).trans
      (h2 ▸ (Set.ncard_insert_le _ _).trans (by simp))
  · simpa using ringKrullDim_add_le_mvPowerSeries k 2

/-- The spectrum of $k[[x, y]]$ is regular. -/
theorem isRegular_spec_powerSeries : IsRegular (Spec (.of (MvPowerSeries (Fin 2) k))) :=
  have := isRegularLocalRing_mvPowerSeries k 2
  (isRegular_spec_iff _).2
    (((IsLocalRing.isRegularRing_tfae (R := MvPowerSeries (Fin 2) k)).out 1 3).1 ‹_›)

instance isNormal_spec_powerSeries : IsNormal (Spec (.of (MvPowerSeries (Fin 2) k))) :=
  isNormal_of_isRegular _ (isRegular_spec_powerSeries k)

/-- The ring $k[[x, y]]$ is complete. -/
private theorem isAdicComplete_powerSeries :
    haveI := isRegularLocalRing_mvPowerSeries k 2
    IsAdicComplete (maximalIdeal (MvPowerSeries (Fin 2) k)) (MvPowerSeries (Fin 2) k) := by
  have : IsAdicComplete (maximalIdeal k) k := by rw [maximalIdeal_eq_bot]; infer_instance
  exact MvPowerSeries.isAdicComplete_maximalIdeal_fin k 2

variable {k} in
/-- The points of the two curves differ. -/
private lemma ne_of_asIdeal_eq_span_X {p q : Spec (.of (MvPowerSeries (Fin 2) k))}
    (hp : p.asIdeal = Ideal.span {MvPowerSeries.X 0})
    (hq : q.asIdeal = Ideal.span {MvPowerSeries.X 1}) : p ≠ q := by
  rintro rfl
  have h := MvPowerSeries.X_dvd_iff.1
    (Ideal.span_singleton_le_span_singleton.1 (hq.symm.trans hp).le)
    (Finsupp.single 1 1) (by simp)
  simp [MvPowerSeries.coeff_X] at h

open scoped Classical in
/-- The coefficients of $aD + bD'$. -/
private lemma single_add_single_apply {Y : Scheme.{u}} (p q w : Y) (a b : ℚ) :
    (Function.locallyFinsuppWithin.single p a + Function.locallyFinsuppWithin.single q b :
      AlgebraicCycle Y ℚ) w = (if w = p then a else 0) + if w = q then b else 0 := by
  simp [Pi.single_apply]

open scoped Classical in
/-- The support of $aD + bD'$ consists of `D` and `D'`. -/
private lemma support_single_add_single {Y : Scheme.{u}} {p q : Y} (hpq : p ≠ q) {a b : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (Function.locallyFinsuppWithin.single p a + Function.locallyFinsuppWithin.single q b :
      AlgebraicCycle Y ℚ).support = {p, q} := by
  ext w
  rw [Function.mem_support, single_add_single_apply]
  obtain rfl | h := eq_or_ne w p
  · simp [hpq, ha]
  · simp [h, hb]

open scoped Classical in
/-- The coefficients of $aD + bD'$ are less than one if `a` and `b` are. -/
private lemma single_add_single_apply_lt_one {Y : Scheme.{u}} {p q : Y} (hpq : p ≠ q) {a b : ℚ}
    (ha : a < 1) (hb : b < 1) (w : Y) :
    (Function.locallyFinsuppWithin.single p a + Function.locallyFinsuppWithin.single q b :
      AlgebraicCycle Y ℚ) w < 1 := by
  rw [single_add_single_apply]
  split_ifs with h h'
  exacts [(hpq (h.symm.trans h')).elim, by simpa, by simpa, by simp]

open scoped Classical in
/-- **Example of [Lan26m, Lemma 9.13 (2)].**  Let `D` and `D'` be the curves $x = 0$ and $y = 0$ on
$W = \operatorname{Spec} k[[x, y]]$, with generic points `p` and `q`, and $0 < a, b < 1$.  Then
$(W, aD + bD')$ is a klt pair: all discrepancies are greater than $-1$ by
`AlgebraicGeometry.neg_one_lt_discrepancy_of_isRegular`. -/
theorem isKltPair_powerSeries {a b : ℚ} (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    {p q : Spec (.of (MvPowerSeries (Fin 2) k))}
    (hp : p.asIdeal = Ideal.span {MvPowerSeries.X 0})
    (hq : q.asIdeal = Ideal.span {MvPowerSeries.X 1}) :
    IsKltPair (Function.locallyFinsuppWithin.single p a +
      Function.locallyFinsuppWithin.single q b : AlgebraicCycle _ ℚ) := by
  have := isRegularLocalRing_mvPowerSeries k 2
  have := isAdicComplete_powerSeries k
  have hR := isRegular_spec_powerSeries k
  have hE := isExcellentScheme_spec (MvPowerSeries (Fin 2) k)
    (isExcellent_of_standard_classes_and_finiteType.{u, u}.2.1 _)
  obtain ⟨ω, hω⟩ := exists_isDualizingComplex_spec_of_isAdicComplete (MvPowerSeries (Fin 2) k)
  obtain ⟨s⟩ := RationalSection.nonempty hω
  have hrs := isRegularSystemOfParametersList_X k
  have hpq : p ≠ q := ne_of_asIdeal_eq_span_X hp hq
  set Δ : AlgebraicCycle _ ℚ := Function.locallyFinsuppWithin.single p a +
      Function.locallyFinsuppWithin.single q b
  have hsupp : Δ.support = {p, q} := support_single_add_single hpq ha.ne' hb.ne'
  have hw : Δ.IsWeilDivisor := by
    intro w hw
    obtain rfl | rfl := hsupp.subset hw
    exacts [coheight_eq_one_of_prime (hrs.prime_get ⟨0, by simp⟩) hp,
      coheight_eq_one_of_prime (hrs.prime_get ⟨1, by simp⟩) hq]
  have hsnc : HasStrictNormalCrossingsSupport Δ.closedSupport :=
    hasStrictNormalCrossingsSupport_pair (R := .of (MvPowerSeries (Fin 2) k)) hR
      hrs hp hq ((congrArg closure hsupp).trans (by rw [← closure_union, Set.singleton_union]))
  have h1 (w) : Δ w < 1 := single_add_single_apply_lt_one hpq ha' hb' w
  refine (isKltPair_iff hω s).2 ⟨hw, ?_, isRatCartier_of_isRegular hR ?_, ?_⟩
  · exact add_nonneg (Function.locallyFinsuppWithin.single_nonneg.2 ha.le)
      (Function.locallyFinsuppWithin.single_nonneg.2 hb.le)
  · refine fun w hw' ↦ by_contra fun h ↦ hw' ?_
    rw [logCanonicalDivisor_apply, not_not.1 (mt (fun h' ↦ hw h') h),
      not_not.1 (mt (fun h' ↦ s.isWeilDivisor_divisor hω h') h), Int.cast_zero, add_zero]
  · intro Y _ _ h _ hh y hy
    exact neg_one_lt_discrepancy_of_isRegular hR hE hw hsnc h1 h hh hω s _ hy

end PowerSeries

end DCAG.Examples
