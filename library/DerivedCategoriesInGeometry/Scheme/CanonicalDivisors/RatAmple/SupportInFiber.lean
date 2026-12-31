/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.NumericalIntersection
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperClosedSubsetUnion
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Birational.ConnectedFibers
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.Topology.NoetherianSpace
public import SchemeTheory.Divisors.DivisorSheaf.UnitSection
public import SchemeTheory.Divisors.RatAmple.Basic
public import SchemeTheory.MorphismsOfSchemes.Fiber.Proper
public import SchemeTheory.PropertiesOfSchemes.NonvanishingPullback.GlobalSections
public import SchemeTheory.Varieties.Curve.SectionDegree
public import SchemeTheory.Varieties.CurveThroughPoint

/-!
# Effective divisors with support in a fibre

Let $\pi \colon W \to X$ be a proper birational morphism of normal integral Noetherian schemes and
`E` a nonzero effective `ℚ`-Cartier `ℚ`-divisor on `W` whose support is contained in the fibre of a
point `x`.  If the support is not the whole fibre, then `E` has positive degree on a curve in the
fibre.

## Main results

* `AlgebraicGeometry.invertibleCurveDegree_pullback_divisorSheaf_pos`: the degree of an effective
  Cartier divisor on a curve which meets its support and is not contained in it.
* `AlgebraicGeometry.exists_curve_fiber_of_closedSupport_ne`: the curve in the fibre.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 10.14.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 0AY8, 0B40 and 0H78.
-/

public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry

variable {W : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W]

/-- An effective Cartier divisor `D` has positive degree on a curve `C` which meets the support of
`D` and is not mapped into it: the section `1` of $\mathcal{O}_W(D)$ restricts to a nonzero section
on `C` with a zero ([Stacks, Tag 0B40]). -/
theorem invertibleCurveDegree_pullback_divisorSheaf_pos {D : AlgebraicCycle W ℤ} (hD : 0 ≤ D)
    (hl : D.IsLocallyPrincipal) {C : Scheme.{u}} [IsIntegral C] (hC : topologicalKrullDim C ≤ 1)
    (k : Type u) [Field k] (p : C ⟶ Spec (.of k)) [IsProper p] (g : C ⟶ W)
    [DCAG.SheafOfModules.IsInvertible W.presheaf W.ringCatSheaf.2 (divisorSheaf D)] {c c' : C}
    (hc : g c ∈ D.toRat.closedSupport) (hc' : g c' ∉ D.toRat.closedSupport) :
    0 < invertibleCurveDegree k p hC ((Scheme.Modules.pullback g).obj (divisorSheaf D)) := by
  obtain ⟨s, hs⟩ := exists_divisorSheafValues_eq_one hD
  have key (y : C) : y ∈ DCAG.Ample.nonvanishingLocus
      ((Scheme.Modules.pullback g).obj (divisorSheaf D)) (pullbackGlobalSections g _ s) ↔
      g y ∉ D.toRat.closedSupport := by
    rw [← DCAG.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections]
    exact mem_nonvanishingLocus_divisorSheaf_iff hD hl hs (g y)
  let t := (DCAG.SectionRingGeometric.sectionsEquivObj Limits.isTerminalTop
    ((Scheme.Modules.pullback g).obj (divisorSheaf D)).val).symm (pullbackGlobalSections g _ s)
  have ht : t.eval (op ⊤) = pullbackGlobalSections g _ s :=
    (DCAG.SectionRingGeometric.sectionsEquivObj _ _).apply_symm_apply _
  have hL : DCAG.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2
      ((Scheme.Modules.pullback g).obj (divisorSheaf D)) := inferInstance
  refine invertibleCurveDegree_pos_of_eval_top_ne_zero k p hC _ (hL := hL) t (fun h0 ↦ ?_)
    ⟨c, fun h ↦ ?_⟩
  · refine (DCAG.Ample.mem_nonvanishingLocus_iff _ _ _).1 ((key c').2 hc') ?_
    have h1 : pullbackGlobalSections g (divisorSheaf D) s = 0 := ht.symm.trans h0
    rw [h1, map_zero]
    exact zero_mem _
  · rw [DCAG.NonvanishingSpelling.stalkNonvanishingLocus_eq, show
      DCAG.NonvanishingSpelling.sectionsEquiv C _ t = pullbackGlobalSections g _ s from ht] at h
    exact (key c).1 h hc

/-- Let `F` be a proper scheme over a field, connected, and `T` a nonempty closed subset, not all of
`F`.  Then there is an integral closed subscheme of `F` of dimension one which meets `T` and is not
contained in it. -/
theorem exists_curve_inter_nonempty_not_subset {F : Scheme.{u}} [ConnectedSpace F] {k : Type u}
    [Field k] (p : F ⟶ Spec (.of k)) [IsProper p] {T : Set F} (hT : IsClosed T) (hne : T.Nonempty)
    (huniv : T ≠ Set.univ) : ∃ (C : Scheme.{u}) (i : C ⟶ F), IsClosedImmersion i ∧ IsIntegral C ∧
      topologicalKrullDim C = 1 ∧ (∃ c, i c ∈ T) ∧ ∃ c, i c ∉ T := by
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace F := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian F := {}
  obtain ⟨Z, hZ, ⟨y, hyZ, hyT⟩, hZT⟩ :=
    NoetherianSpace.exists_irreducibleComponents_inter_nonempty hT hne huniv
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩
  have hr : Set.range I.subschemeι = Z := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have : IrreducibleSpace I.subscheme :=
    Scheme.IdealSheafData.irreducibleSpace_subscheme F I (hr ▸ hZ.1)
  have : IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace I.subschemeι
  have hT' : IsClosed (I.subschemeι ⁻¹' T) := hT.preimage I.subschemeι.continuous
  obtain ⟨y', rfl⟩ : y ∈ Set.range I.subschemeι := hr ▸ hyZ
  obtain ⟨z, hzT, hz⟩ := hT'.exists_closed_singleton ⟨y', hyT⟩
  obtain ⟨Z', hint, hdim, hzZ, hZ'⟩ := Scheme.exists_integral_curve_not_subset
    (I.subschemeι ≫ p) hz hT' hzT fun h ↦ hZT <| by
      rw [← hr]
      rintro _ ⟨w, rfl⟩
      exact h.symm.subset (Set.mem_univ w)
  let J := Scheme.IdealSheafData.vanishingIdeal Z'
  have hr' : Set.range J.subschemeι = Z' := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  obtain ⟨w, hwZ, hw⟩ := Set.not_subset.1 hZ'
  obtain ⟨c, rfl⟩ : z ∈ Set.range J.subschemeι := hr' ▸ hzZ
  obtain ⟨c', rfl⟩ : w ∈ Set.range J.subschemeι := hr' ▸ hwZ
  exact ⟨_, J.subschemeι ≫ I.subschemeι, inferInstance, hint, hdim, ⟨c, hzT⟩, ⟨c', hw⟩⟩

/-- Let $\pi \colon W \to X$ be a proper birational morphism from a normal scheme to a normal
integral Noetherian scheme, and `D` a nonzero effective Cartier divisor on `W` with support in the
fibre of `x`.  If the support is not the whole fibre, then there is a curve in the fibre on which
`D` has positive degree. -/
theorem exists_curve_fiber_of_closedSupport_ne {X : Scheme.{u}} [IsNormal X] [IsIntegral X]
    [IsNoetherian X] (π : W ⟶ X) [IsProper π] (hπ : IsBirational π) {x : X}
    {D : AlgebraicCycle W ℤ} (hD : 0 ≤ D) (hD0 : D ≠ 0) (hl : D.IsLocallyPrincipal)
    [DCAG.SheafOfModules.IsInvertible W.presheaf W.ringCatSheaf.2 (divisorSheaf D)]
    (hsupp : (D.toRat.closedSupport : Set W) ⊆ π ⁻¹' {x})
    (hne : (D.toRat.closedSupport : Set W) ≠ π ⁻¹' {x}) :
    ∃ (C : Scheme.{u}) (i : C ⟶ π.fiber x) (_ : IsClosedImmersion i) (_ : IsIntegral C)
      (hC : topologicalKrullDim C = 1), 0 < invertibleCurveDegree (X.residueField x)
        (i ≫ π.fiberToSpecResidueField x) hC.le
        ((Scheme.Modules.pullback (i ≫ π.fiberι x)).obj (divisorSheaf D)) := by
  have := hπ.connectedSpace_fiber x
  have hr : Set.range (π.fiberι x) = π ⁻¹' {x} := π.range_fiberι x
  obtain ⟨w, hw⟩ : ∃ w, D w ≠ 0 := by
    by_contra h
    push Not at h
    exact hD0 (DFunLike.ext _ _ h)
  have hwS : w ∈ D.toRat.closedSupport :=
    AlgebraicCycle.mem_closedSupport_iff.2 ⟨w, by simpa using hw, specializes_rfl⟩
  obtain ⟨y, rfl⟩ : w ∈ Set.range (π.fiberι x) := hr ▸ hsupp hwS
  obtain ⟨C, i, hi, hint, hdim, ⟨c, hc⟩, ⟨c', hc'⟩⟩ := exists_curve_inter_nonempty_not_subset
    (k := X.residueField x) (π.fiberToSpecResidueField x)
    (T := π.fiberι x ⁻¹' D.toRat.closedSupport)
    (D.toRat.closedSupport.isClosed.preimage (π.fiberι x).continuous) ⟨y, hwS⟩ fun h ↦ hne <| by
      refine hsupp.antisymm ?_
      rw [← hr]
      rintro _ ⟨w, rfl⟩
      exact h.symm.subset (Set.mem_univ w)
  exact ⟨C, i, hi, hint, hdim, invertibleCurveDegree_pullback_divisorSheaf_pos hD hl hdim.le _ _ _
    hc hc'⟩

end AlgebraicGeometry
