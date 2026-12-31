/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.CanonicalDivisor.Basic
public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Discrepancy.Basic
public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Pairs.Basic
public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Pairs.DimensionOne
public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.RationalSection.Basic
public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.RationalSection.Existence
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverField.DualizingComplex
public import SchemeTheory.ChowHomologyAndChernClasses.DominantMorphisms
public import SchemeTheory.ChowHomologyAndChernClasses.ProjectiveIdentity
public import SchemeTheory.Divisors.RatCartier.LocalEquation
public import SchemeTheory.Divisors.StrictNormalCrossings.Basic
public import SchemeTheory.EtaleCohomology.Curves.ClosedPointCodimension
public import SchemeTheory.MorphismsOfSchemes.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.Birational.LogResolution.Defs
public import SchemeTheory.MorphismsOfSchemes.Birational.StrictTransform.Existence

/-!
# Examples of klt pairs and of log resolutions

The spectrum of a field `k` of characteristic zero is of klt type, with $\Delta = 0$, and
$(\operatorname{Spec} k, 0)$ is also a canonical pair.  The identity of a regular scheme `W` is a
log resolution of $(W, 0)$.

## Main results

* `DCAG.Examples.isKltType_spec`: the spectrum of a field of characteristic zero is of klt
  type.
* `DCAG.Examples.isCanonicalPair_zero_spec`: with $\Delta = 0$ it is a canonical pair.
* `DCAG.Examples.isLogResolution_id`: the identity of a regular scheme is a log resolution.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.9.
-/

@[expose] public section

open CategoryTheory Order AlgebraicGeometry
open DCAG.Duality AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace DCAG.Examples

section Field

variable (k : Type u) [Field k]

instance isNormal_spec : IsNormal (Spec (.of k)) :=
  isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed k)

/-- The spectrum of a field has dimension zero. -/
theorem topologicalKrullDim_spec : topologicalKrullDim (Spec (.of k)) = 0 :=
  (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim k).trans (ringKrullDim_eq_zero_of_field k)

/-- The spectrum of a field has no point of codimension one. -/
theorem coheight_spec_ne_one (w : Spec (.of k)) : coheight w ≠ 1 := fun h ↦ by
  have h1 := (coheight_le_topologicalKrullDim w).trans (topologicalKrullDim_spec k).le
  rw [h] at h1
  exact absurd h1 (by decide)

/-- Every divisor on the spectrum of a field is zero. -/
theorem isWeilDivisor_apply_spec {D : AlgebraicCycle (Spec (.of k)) ℤ} (hD : D.IsWeilDivisor)
    (w : Spec (.of k)) : D w = 0 :=
  not_not.1 fun h ↦ coheight_spec_ne_one k w (hD h)

/-- The zero cycle on the spectrum of a field is a Weil divisor. -/
theorem isWeilDivisor_zero_spec : (0 : AlgebraicCycle (Spec (.of k)) ℚ).IsWeilDivisor :=
  fun _ h ↦ (h rfl).elim

/-- The spectrum of a field has a dualizing complex. -/
theorem exists_isDualizingComplex_spec :
    ∃ ω : quasiCoherentDerivedCategory (Spec (.of k)), IsDualizingComplex ω.obj :=
  ⟨_, isDualizingComplex_relativeDualizingComplex_of_isProper (𝟙 _)⟩

/-- On the spectrum of a field $K_W + 0$ is `ℚ`-Cartier. -/
theorem isRatCartier_logCanonicalDivisor_zero_spec
    {ω : quasiCoherentDerivedCategory (Spec (.of k))} (hω : IsDualizingComplex ω.obj)
    (s : RationalSection ω.obj) : IsRatCartier (logCanonicalDivisor hω s 0) := by
  have h1 : logCanonicalDivisor hω s 0 =
      (principalCycle (1 : (Spec (.of k)).GenericFunctions)).toRat := by
    ext w
    refine (logCanonicalDivisor_apply hω s 0 w).trans ?_
    refine (congrArg (fun a : ℤ ↦ (a : ℚ) + 0)
      (isWeilDivisor_apply_spec k (s.isWeilDivisor_divisor hω) w)).trans ?_
    rw [AlgebraicCycle.toRat_apply,
      isWeilDivisor_apply_spec k (isWeilDivisor_principalCycle _) w, add_zero]
  rw [h1]
  exact isRatCartier_principalCycle fun η ↦ one_ne_zero

/-- With $\Delta = 0$, the spectrum of a field is a klt pair. -/
theorem isKltPair_zero_spec : IsKltPair (0 : AlgebraicCycle (Spec (.of k)) ℚ) := by
  obtain ⟨ω, hω⟩ := exists_isDualizingComplex_spec k
  obtain ⟨s⟩ := RationalSection.nonempty hω
  exact (isKltPair_iff_of_topologicalKrullDim_le_one
    ((topologicalKrullDim_spec k).le.trans zero_le_one)
    ⟨isWeilDivisor_zero_spec k, le_rfl, ω, hω, s,
      isRatCartier_logCanonicalDivisor_zero_spec k hω s⟩).2 fun _ ↦ one_pos

/-- With $\Delta = 0$, the spectrum of a field is a canonical pair. -/
theorem isCanonicalPair_zero_spec : IsCanonicalPair (0 : AlgebraicCycle (Spec (.of k)) ℚ) := by
  obtain ⟨ω, hω⟩ := exists_isDualizingComplex_spec k
  obtain ⟨s⟩ := RationalSection.nonempty hω
  refine ⟨isWeilDivisor_zero_spec k, le_rfl, fun _ ↦ zero_le_one, ω, hω, s,
    isRatCartier_logCanonicalDivisor_zero_spec k hω s, fun Y _ _ h _ hh y hy ↦ (hy.2 ?_).elim⟩
  refine mem_isoOpen_of_coheight_le_one h hh ?_
  exact_mod_cast (coheight_le_topologicalKrullDim (h y)).trans
    ((topologicalKrullDim_spec k).le.trans zero_le_one)

/-- The spectrum of a field of characteristic zero is of klt type. -/
theorem isKltType_spec [CharZero k] : IsKltType (Spec (.of k)) where
  isExcellent := isExcellentScheme_of_locallyOfFiniteType_over_field k (𝟙 _)
  over_rat := ⟨Spec.map (CommRingCat.ofHom ((algebraMap ℚ k).comp ULift.ringEquiv.toRingHom))⟩
  exists_isKltPair := ⟨0, isKltPair_zero_spec k⟩

end Field

/-- The identity of a regular scheme `W` is a log resolution of $(W, 0)$. -/
theorem isLogResolution_id {W : Scheme.{u}} [IsNoetherian W] (hW : IsRegular W) :
    IsLogResolution (𝟙 W) (0 : AlgebraicCycle W ℚ) := by
  have h1 (y : W) : (𝟙 W : W ⟶ W) y ∈ (𝟙 W : W ⟶ W).isoOpen :=
    (𝟙 W : W ⟶ W).mem_isoOpen_iff.2 ⟨⊤, trivial, inferInstance⟩
  refine ⟨isProjective_id W, DCAG.Chow.isBirational_id W, hW, fun y hy _ ↦ (hy (h1 y)).elim, ?_⟩
  refine (hasStrictNormalCrossingsSupport_iff (T := ∅) hW (by simp) ?_).2 fun y ↦ ?_
  · refine (Set.eq_empty_iff_forall_notMem.2 ?_).trans (by simp)
    rintro y (hy | hy)
    · exact hy (h1 y)
    · obtain ⟨z, hz, -⟩ := AlgebraicCycle.mem_closedSupport_iff.1 hy
      exact hz (strictTransformCycle_apply_of_mem _ _ (h1 z))
  · have := hW.isRegularLocalRing_stalk y
    obtain ⟨rs, hrs⟩ := (IsLocalRing.isRegularLocalRing_iff_hasRegularSystemOfParameters
      (R := W.presheaf.stalk y)).1 inferInstance
    exact ⟨rs, ⟨fun t ↦ t.1.2.elim, fun t ↦ t.1.2.elim⟩, hrs, fun t ↦ t.1.2.elim⟩

end DCAG.Examples
