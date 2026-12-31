/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.GeometricPointNeighborhoodLift
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.RegularLocus
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.Examples.ArithmeticConic.Family

/-!
# The regular loci of the conic `xy = 25z²` over `ℤ[√-3]` and of its base

Let `R = ℤ[√-3]` and let `f : Y ⟶ Spec R` be the conic `xy = 25z²`, as a morphism of algebraic
spaces.  The base is regular exactly at the points other than `𝔭₂ = (2, 1 + √-3)`.  The algebraic
space `Y` is regular at no point over `𝔭₂`, and it is not regular at some point over `(5)`.

## Main definitions

* `DCAG.Examples.ArithmeticConic.pointTwo`, `…pointFive`: the points `𝔭₂` and `(5)`.

## Main results

* `DCAG.Examples.ArithmeticConic.regularLocus_base`: the regular locus of the base.
* `DCAG.Examples.ArithmeticConic.notMem_regularLocus_of_ptsMap_conic_eq_pointTwo`: the
  points of `Y` over `𝔭₂`.
* `DCAG.Examples.ArithmeticConic.pointFive_mem_image_compl_regularLocus`: the points of `Y`
  over `(5)`.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Example 8.5.
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Space CategoryTheory
open DCAG.AlgebraicSpace

universe u

namespace DCAG.Examples.ArithmeticConic

section BasePoints

variable {B : BigFppfSite.{u}} (hR : B.Contains (Spec (.of BaseRing.{u})))

/-- The bijection `basePointsEquiv` is that of the points of a scheme. -/
theorem basePointsEquiv_eq :
    basePointsEquiv hR = pointsEquivScheme B _ hR (baseObject hR) :=
  rfl

end BasePoints

variable (B : BigFppfSite.{u})

/-- `Spec ℤ[√-3]` lies in every big fppf site. -/
local notation "hR" => Space.contains_spec_of_countable B BaseRing

/-- The points of the conic, as an algebraic space, are the points of the scheme `Y`. -/
def totalPointsEquiv : Pts (total hR) ≃ conicOverBase.{u} :=
  pointsEquivScheme B _ hR (conicObject hR)

/-- The point `𝔭₂ = (2, 1 + √-3)` of the base. -/
def pointTwo : Pts (base hR) := (basePointsEquiv hR).symm ⟨basePrimeTwo, inferInstance⟩

/-- The point `(5)` of the base. -/
def pointFive : Pts (base hR) := (basePointsEquiv hR).symm ⟨Ideal.span {5}, inferInstance⟩

/-- A point of the base is `𝔭₂` if and only if its prime ideal is. -/
theorem eq_pointTwo_iff {p : Pts (base hR)} :
    p = pointTwo B ↔ (basePointsEquiv hR p).asIdeal = basePrimeTwo :=
  (Equiv.eq_symm_apply _).trans PrimeSpectrum.ext_iff

/-- A point of the base is `(5)` if and only if its prime ideal is. -/
theorem eq_pointFive_iff {p : Pts (base hR)} :
    p = pointFive B ↔ (basePointsEquiv hR p).asIdeal = Ideal.span {5} :=
  (Equiv.eq_symm_apply _).trans PrimeSpectrum.ext_iff

/-- The map `|f|` on points is the map of topological spaces underlying the conic. -/
theorem basePointsEquiv_ptsMap_conic (y : Pts (total hR)) :
    basePointsEquiv hR (ptsMap (conic hR) y) = conicMap (totalPointsEquiv B y) := by
  obtain ⟨y, rfl⟩ := (totalPointsEquiv B).symm.surjective y
  rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply]
  rw [basePointsEquiv_eq]
  exact (pointsEquivScheme_symm_map B _ hR (conicSiteHom hR) y).symm

/-- The base is regular at a point if and only if the scheme `Spec R` is. -/
theorem mem_regularLocus_base_iff (p : Pts (base hR)) :
    p ∈ DCAG.AlgebraicSpace.regularLocus (base hR) ↔
      basePointsEquiv hR p ∈ AlgebraicGeometry.regularLocus (Spec (.of BaseRing.{u})) := by
  rw [basePointsEquiv_eq]
  exact mem_regularLocus_yonedaSpace_iff (baseObject hR) p

/-- The algebraic space `Y` is regular at a point if and only if the scheme `Y` is. -/
theorem mem_regularLocus_total_iff (y : Pts (total hR)) :
    y ∈ DCAG.AlgebraicSpace.regularLocus (total hR) ↔
      totalPointsEquiv B y ∈ AlgebraicGeometry.regularLocus conicOverBase.{u} :=
  mem_regularLocus_yonedaSpace_iff (conicObject hR) y

/-- **The regular locus of the base** is `|Spec R| ∖ {𝔭₂}`. -/
theorem regularLocus_base : DCAG.AlgebraicSpace.regularLocus (base hR) =
    {pointTwo B}ᶜ := by
  ext p
  rw [mem_regularLocus_base_iff, mem_regularLocus_spec_iff, Set.mem_compl_singleton_iff, Ne, Ne,
    eq_pointTwo_iff]

/-- **`Y` is regular at no point over `𝔭₂`.** -/
theorem notMem_regularLocus_of_ptsMap_conic_eq_pointTwo (y : Pts (total hR))
    (hy : ptsMap (conic hR) y = pointTwo B) :
    y ∉ DCAG.AlgebraicSpace.regularLocus (total hR) := by
  rw [mem_regularLocus_total_iff]
  refine not_isRegularLocalRing_stalk_conic_over_primeTwo _ ?_
  rwa [← basePointsEquiv_ptsMap_conic, ← eq_pointTwo_iff]

/-- **Example 8.5** (`ex:arithmetic_conic_bundle`), the comparison with Corollary 8.2. `Y` is not
regular at some point over `(5)`, that is, `(5) ∈ |f|(|Y| ∖ reg(Y))`.

Source statement: "In particular, \Cref{cor:regular_total_spaces} does not detect $(5)$." -/
@[paper Lan26g "ex:arithmetic_conic_bundle" "(not detected)"]
theorem pointFive_mem_image_compl_regularLocus :
    pointFive B ∈ ptsMap (conic hR) '' (DCAG.AlgebraicSpace.regularLocus (total hR))ᶜ := by
  obtain ⟨j, -, q, -, -, -, -, -, hv, -, -, -, hreg⟩ := exists_stalk_conic_over_five.{u}
  refine ⟨(totalPointsEquiv B).symm (j q), ?_, ?_⟩
  · rwa [Set.mem_compl_iff, mem_regularLocus_total_iff, Equiv.apply_symm_apply]
  · rwa [eq_pointFive_iff, basePointsEquiv_ptsMap_conic, Equiv.apply_symm_apply]

/-- The points `𝔭₂` and `(5)` of the base are different. -/
theorem pointFive_ne_pointTwo : pointFive B ≠ pointTwo B := by
  intro h
  have h5 : (5 : BaseRing.{u}) ∈ basePrimeTwo.{u} := by
    rw [← (eq_pointTwo_iff B).1 h, (eq_pointFive_iff B).1 rfl]
    exact Ideal.mem_span_singleton_self _
  have h2 : (2 : BaseRing.{u}) ∈ basePrimeTwo.{u} := two_mem_basePrimeTwo
  refine (instIsMaximalBasePrimeTwo.{u}).ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  have h1 := basePrimeTwo.{u}.sub_mem h5 (basePrimeTwo.{u}.mul_mem_left 2 h2)
  norm_num at h1
  exact h1

end DCAG.Examples.ArithmeticConic
