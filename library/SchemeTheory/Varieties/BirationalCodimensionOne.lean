/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Data.ENat.BigOperators
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.Tactic
public import Preliminaries.CommutativeAlgebra.Support.Finite
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import Preliminaries.SheavesOfModules.StalkTensor
public import Preliminaries.Topology.Dimension.Codimension
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Pullback
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.IdealSheafResolution
public import SchemeTheory.Divisors.AssociatedPoints
public import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import SchemeTheory.Divisors.EffectiveCartier.Codimension
public import SchemeTheory.Divisors.EffectiveCartierComplement
public import SchemeTheory.Divisors.EffectiveCartierStalk.Stalkwise
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.Birational.Dominant
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import SchemeTheory.MorphismsOfSchemes.Dominant.FunctionFieldMap
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.ResidueFieldDegree
public import SchemeTheory.MorphismsOfSchemes.QuasiSeparated.LocalizedRestriction
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import SchemeTheory.PropertiesOfSchemes.NormalStalkDvr
public import SchemeTheory.Varieties.Defs.Fibre
public import SchemeTheory.Varieties.Geometric.BirationalIsomorphismLocusCodimensionZero
public import SchemeTheory.Varieties.Geometric.BirationalIsomorphismLocusDVR
import SchemeTheory.Divisors.GenericFunctions.Basic

/-!
# Points of codimension one under a proper birational morphism

Let `h : Y ⟶ W` be a proper birational morphism from a reduced scheme to a normal Noetherian
scheme. Then `h` is an isomorphism over a neighbourhood of every point of codimension at most one
([Stacks, Tag 0BFP]). So every point `w` of codimension one of `W` has a strict transform: the
unique point above it, with the same local ring. Orders of vanishing there agree by AxiomMath's
`DCAG.Chow.ord_dominantFunctionFieldMap_of_isIso_stalkMap`.

## Main results

* `AlgebraicGeometry.exists_isIso_restrict_of_coheight_le_one`: `h` is an isomorphism over a
  neighbourhood of a point of codimension at most one.
* `AlgebraicGeometry.two_le_coheight_apply_of_not_isIso_restrict`: the image of an exceptional point
  has codimension at least two.
* `AlgebraicGeometry.existsUnique_strictTransform`: the strict transform of a point of codimension
  one.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.6.
* [Stacks Project, Tag 0BFP](https://stacks.math.columbia.edu/tag/0BFP)
-/

public section

open CategoryTheory TopologicalSpace Order

universe u

namespace AlgebraicGeometry

variable {Y W : Scheme.{u}} (h : Y ⟶ W)

/-- A proper birational morphism from a reduced scheme onto a normal Noetherian scheme is an
isomorphism over a neighbourhood of every point of codimension at most one ([Lan26m, Lemma 9.6],
[Stacks, Tag 0BFP]). -/
theorem exists_isIso_restrict_of_coheight_le_one [IsNoetherian W] [IsNormal W] [IsReduced Y]
    [IsProper h] (hh : IsBirational h) {w : W} (hw : coheight w ≤ 1) :
    ∃ U : W.Opens, w ∈ U ∧ IsIso (h ∣_ U) := by
  rcases Order.le_one_iff.mp hw with h0 | h1
  · refine exists_isIso_restrict_of_mem_genericPoints h hh w ?_
    exact (mem_genericPoints_iff_isMax W w).mpr (Order.coheight_eq_zero.mp h0)
  · have : IsDomain (W.presheaf.stalk w) := (IsNormal.stalk_isDomain w)
    have := isDiscreteValuationRing_stalk_of_coheight_eq_one h1
    exact exists_isIso_restrict_of_isDiscreteValuationRing h hh w

/-- If `h` is an isomorphism over `U`, every point of `U` has exactly one point above it. -/
theorem existsUnique_apply_eq_of_isIso_restrict (U : W.Opens) [IsIso (h ∣_ U)] {w : W}
    (hw : w ∈ U) : ∃! y : Y, h y = w := by
  have hb : Function.Bijective (h ∣_ U) := (Scheme.homeoOfIso (asIso (h ∣_ U))).bijective
  obtain ⟨y, hy⟩ := hb.2 ⟨w, hw⟩
  refine ⟨y.1, (morphismRestrict_base_coe h U y).symm.trans (congrArg Subtype.val hy),
    fun z hz ↦ ?_⟩
  have hzU : z ∈ h ⁻¹ᵁ U := by change h z ∈ U; rwa [hz]
  have : (⟨z, hzU⟩ : h ⁻¹ᵁ U) = y := hb.1 (Subtype.ext (by
    rw [hy]; exact (morphismRestrict_base_coe h U ⟨z, hzU⟩).trans hz))
  exact congrArg Subtype.val this

/-- If `h` is an isomorphism over `U`, its maps of local rings at the points above `U` are
isomorphisms. -/
theorem isIso_stalkMap_of_isIso_restrict (U : W.Opens) [IsIso (h ∣_ U)] {y : Y}
    (hy : h y ∈ U) : IsIso (h.stalkMap y) := by
  let z : (h ⁻¹ᵁ U).toScheme := ⟨y, hy⟩
  have e := morphismRestrictStalkMap h U z
  have : IsIso ((h ∣_ U).stalkMap z) := inferInstance
  exact ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff e).mp this

/-- If `h` is an isomorphism over `U`, it preserves the codimension of the points above `U`. -/
theorem coheight_apply_of_isIso_restrict (U : W.Opens) [IsIso (h ∣_ U)] {y : Y}
    (hy : h y ∈ U) : coheight (h y) = coheight y := by
  have := isIso_stalkMap_of_isIso_restrict h U hy
  exact Scheme.coheight_apply_of_isIso_stalkMap h y

/-- The image of a point near which `h` is not an isomorphism over the base has codimension at least
two ([Lan26m, Lemma 9.6]). -/
theorem two_le_coheight_apply_of_not_isIso_restrict [IsNoetherian W] [IsNormal W] [IsReduced Y]
    [IsProper h] (hh : IsBirational h) {y : Y}
    (hy : ∀ U : W.Opens, h y ∈ U → ¬ IsIso (h ∣_ U)) : 2 ≤ coheight (h y) := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨U, hU, hiso⟩ := exists_isIso_restrict_of_coheight_le_one h hh
    (Order.lt_add_one_iff_of_not_isMax (by simp) |>.mp (by simpa [one_add_one_eq_two] using hlt))
  exact hy U hU hiso

/-- At a point where the map of local rings is an isomorphism, the two local rings are the same
subring of the function field. -/
theorem range_algebraMap_stalk_eq_map_of_isIso_stalkMap [IsIntegral Y] [IsIntegral W]
    [IsDominant h] (y : Y) [IsIso (h.stalkMap y)] :
    (algebraMap (Y.presheaf.stalk y) Y.functionField).range =
      (algebraMap (W.presheaf.stalk (h y)) W.functionField).range.map
        (dominantFunctionFieldMap h) := by
  ext z
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso (h.stalkMap y)).2 b
    exact ⟨_, ⟨a, rfl⟩, (DCAG.Chow.algebraMap_functionField_stalkMap h y a).symm⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, DCAG.Chow.algebraMap_functionField_stalkMap h y a⟩

/-- **The strict transform of a point of codimension one**: above such a point there is exactly one
point; it has codimension one and the same local ring ([Lan26m, Lemma 9.6]). -/
theorem existsUnique_strictTransform [IsNoetherian W] [IsNormal W] [IsReduced Y]
    [IsProper h] (hh : IsBirational h) {w : W} (hw : coheight w = 1) :
    ∃! y : Y, h y = w ∧ coheight y = 1 ∧ IsIso (h.stalkMap y) := by
  obtain ⟨U, hU, hiso⟩ := exists_isIso_restrict_of_coheight_le_one h hh hw.le
  obtain ⟨y, rfl, hy⟩ := existsUnique_apply_eq_of_isIso_restrict h U hU
  exact ⟨y, ⟨rfl, (coheight_apply_of_isIso_restrict h U hU).symm.trans hw,
    isIso_stalkMap_of_isIso_restrict h U hU⟩, fun z hz ↦ hy z hz.1⟩

end AlgebraicGeometry
