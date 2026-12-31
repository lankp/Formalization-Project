/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ReasonableFromGenericPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

import AlgebraicSpaceTheory.DecentAlgebraicSpaces.QuasiCompactMonomorphicPoint
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import Mathlib.LinearAlgebra.Matrix.Rank
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CodimensionZeroPoints

/-!
# Reasonable algebraic spaces and generic points

## Main results

* `AlgebraicGeometry.Space.isReasonableSpace_of_finite_irreducibleComponents_of_mono`: an algebraic
  space is reasonable if its quasi-compact étale charts have finitely many irreducible components
  and its points of codimension zero are represented by monomorphisms from spectra of fields

## References

* [Stacks Project, Tag 0BB8](https://stacks.math.columbia.edu/tag/0BB8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Morphisms

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `U ⟶ X` be an étale chart whose source has finitely many irreducible components, and let
`Spec k ⟶ X` be a monomorphism over a point of codimension zero. Then `U ×_X Spec k` is finite
locally free over `k`. -/
private theorem exists_isFiniteLocallyFreeOfRank_snd_of_mono
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {U : BigFppfOver B S hS} {φ : yoneda.obj U ⟶ X}
    (hφ : (MorphismProperty.inverseImage (@Etale.{u}) (BigFppfOver.toScheme B S hS)).presheaf φ)
    (hU : (genericPoints ((BigFppfOver.toScheme B S hS).obj U)).Finite)
    (p : FieldValuedPoint B S hS X) (hp : Mono (yonedaEquiv.symm p.value))
    (hdim : localRingDimension B S hS (p.class B S hS X) = 0) :
    ∃ r : ℕ, IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B S hS).map
      (hφ.rep.snd (yonedaEquiv.symm p.value))) r := by
  have hfib : (pointsMap B S hS (yoneda.obj U) φ ⁻¹' {p.class B S hS X}).Finite := by
    refine (hU.preimage (injective_pointsToScheme B S hS U).injOn).subset fun y hy ↦ ?_
    exact (localRingDimension_eq_zero_iff_all_etale_genericPoints B S hS hX _).1 hdim U φ _
      ((isEtale_iff_presheaf_of_yoneda B S hS φ).2 hφ) (hy ▸ chartPoint_pointsToScheme B S hS U φ y)
  have := finite_toScheme_of_isPullback_fieldMorphism B S hS X p hp φ hfib _ _
    (hφ.rep.isPullback' (yonedaEquiv.symm p.value))
  have : Etale ((BigFppfOver.toScheme B S hS).map (hφ.rep.snd (yonedaEquiv.symm p.value))) :=
    hφ.property_snd _
  exact exists_isFiniteLocallyFreeOfRank_of_etale (k := p.carrier) _

/-- Let `U ⟶ X` be a chart and `Spec k ⟶ X` a morphism such that `U ×_X Spec k` has degree at least
`n > 0` over `k`. Then the point of `X` lies in the image of `U`. -/
private theorem class_mem_range_of_degreeGe
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U : BigFppfOver B S hS} {φ : yoneda.obj U ⟶ X}
    (hφ : yoneda.relativelyRepresentable φ) (p : FieldValuedPoint B S hS X) {n : ℕ} (hn : 0 < n)
    (h : DegreeGe ((BigFppfOver.toScheme B S hS).map (hφ.snd (yonedaEquiv.symm p.value))) n) :
    p.class B S hS X ∈ Set.range (pointsMap B S hS (yoneda.obj U) φ) := by
  rcases isEmpty_or_nonempty ((BigFppfOver.toScheme B S hS).obj
    (hφ.pullback (yonedaEquiv.symm p.value))) with h' | ⟨⟨v⟩⟩
  · have : IsAffine ((BigFppfOver.toScheme B S hS).obj p.siteObject) :=
      inferInstanceAs (IsAffine (Spec (.of p.carrier)))
    exact absurd h (not_degreeGe_of_isFiniteLocallyFreeOfRank (k := p.carrier)
      (isFiniteLocallyFreeOfRank_zero_of_isEmpty _) hn)
  · let w := (pointsEquivScheme B S hS _).symm v
    exact ⟨pointsMap B S hS _ (hφ.fst (yonedaEquiv.symm p.value)) w,
      (pointsMap_apply_comm B S hS (hφ.isPullback _).w w).trans
        (FieldValuedPoint.pointsMap_eq_class B S hS p _)⟩

/-- Let `U ⟶ X` be an étale chart whose source has finitely many irreducible components, and let
`Y_0, Y_1, …` be the open subspaces over which the fibres have degree at least `0, 1, …`. If every
point of codimension zero of `X` is represented by a monomorphism from the spectrum of a field, then
the image of `U` does not meet `Y_n` for some `n > 0`. -/
private theorem exists_pos_forall_pointsMap_notMem_range
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {U : BigFppfOver B S hS} {φ : yoneda.obj U ⟶ X}
    (hφ : (MorphismProperty.inverseImage (@Etale.{u}) (BigFppfOver.toScheme B S hS)).presheaf φ)
    (hgen : (genericPoints ((BigFppfOver.toScheme B S hS).obj U)).Finite)
    (hgeneric : ∀ x : points B S hS X, localRingDimension B S hS x = 0 →
      ∃ p : FieldValuedPoint B S hS X, p.class B S hS X = x ∧ Mono (yonedaEquiv.symm p.value))
    {Y : ℕ → Subfunctor X} (hYo : ∀ d, IsOpenImmersion B S hS (Y d).ι)
    (hdeg : ∀ (d : ℕ) (p : FieldValuedPoint B S hS X),
      DegreeGe ((BigFppfOver.toScheme B S hS).map (hφ.rep.snd (yonedaEquiv.symm p.value))) d ↔
        p.class B S hS X ∈ Set.range (pointsMap B S hS _ (Y d).ι)) :
    ∃ n : ℕ, 0 < n ∧ ∀ y : points B S hS (yoneda.obj U),
      pointsMap B S hS _ φ y ∉ Set.range (pointsMap B S hS _ (Y n).ι) := by
  have hchart (y : (BigFppfOver.toScheme B S hS).obj U) : ChartPoint B S hS U φ y
      (pointsMap B S hS _ φ ((schemePointsHomeomorph B S hS U).symm y)) := by
    have := chartPoint_pointsToScheme B S hS U φ ((schemePointsHomeomorph B S hS U).symm y)
    rwa [show pointsToScheme B S hS U _ = y from
      (schemePointsHomeomorph B S hS U).apply_symm_apply y] at this
  have hgenY : ∀ y ∈ genericPoints ((BigFppfOver.toScheme B S hS).obj U), ∀ᶠ n in Filter.atTop,
      pointsMap B S hS _ φ ((schemePointsHomeomorph B S hS U).symm y) ∉
        Set.range (pointsMap B S hS _ (Y n).ι) := by
    intro y hy
    have hdim := (localRingDimension_eq_zero_iff_exists_etale_genericPoint B S hS hX
      (pointsMap B S hS _ φ ((schemePointsHomeomorph B S hS U).symm y))).2
      ⟨U, φ, y, (isEtale_iff_presheaf_of_yoneda B S hS φ).2 hφ, hchart y, hy⟩
    obtain ⟨p, hpc, hpm⟩ := hgeneric _ hdim
    obtain ⟨r, hr⟩ := exists_isFiniteLocallyFreeOfRank_snd_of_mono B S hS hX hφ hgen p hpm
      (hpc ▸ hdim)
    filter_upwards [Filter.eventually_gt_atTop r] with n hn hyn
    exact not_degreeGe_of_isFiniteLocallyFreeOfRank (k := p.carrier) hr hn
      ((hdeg n p).2 (hpc ▸ hyn))
  obtain ⟨n, hn, hn0⟩ := (((Filter.eventually_all_finite hgen).2 hgenY).and
    (Filter.eventually_gt_atTop 0)).exists
  refine ⟨n, hn0, fun y hy ↦ ?_⟩
  have hopen := (isOpen_range_pointsMap_of_isOpenImmersion B S hS (Y n).ι (hYo n)).preimage
    ((continuous_pointsMap B S hS φ).comp (schemePointsHomeomorph B S hS U).symm.continuous)
  obtain ⟨z, hzY, hz⟩ := (dense_iff_closure_eq.2 genericPoints.closure).inter_open_nonempty _
    hopen
    ⟨schemePointsHomeomorph B S hS U y, by simpa using hy⟩
  exact hn z hz hzY

/-- Let `X` be an algebraic space such that every quasi-compact scheme étale over `X` has finitely
many irreducible components, and every point of codimension zero is represented by a monomorphism
from the spectrum of a field. Then `X` is reasonable ([Stacks, Tag 0BB8]). -/
@[stacks 0BB8]
theorem isReasonableSpace_of_finite_irreducibleComponents_of_mono
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)
    (hfinite : ∀ U : BigFppfOver B S hS,
      CompactSpace ((BigFppfOver.toScheme B S hS).obj U) →
      ∀ f : yoneda.obj U ⟶ X,
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS))) f →
        (irreducibleComponents ((BigFppfOver.toScheme B S hS).obj U)).Finite)
    (hgeneric : ∀ x : points B S hS X, localRingDimension B S hS x = 0 →
      ∃ p : FieldValuedPoint B S hS X,
        p.class B S hS X = x ∧ Mono (yonedaEquiv.symm p.value)) :
    IsReasonableSpace B S hS X := by
  intro U hU φ hφ
  have := hU
  have hgen := genericPoints.finite (hfinite U inferInstance φ hφ)
  obtain ⟨Y, -, -, hYo, hY⟩ := exists_antitone_isOpenSubspace_iff_fibre_degree_ge B S hS hX φ
    (isFlat_of_presheafEtale B S hS hφ) (isLocallyOfFinitePresentation_of_presheafEtale B S hS hφ)
    (isSeparated_of_scheme_isSeparated B S hS inferInstance φ)
    (isLocallyQuasiFinite_of_presheafEtale B S hS hφ)
  have hdeg (d : ℕ) (p : FieldValuedPoint B S hS X) :=
    ((degreeGe_iff_presheaf B S hS hφ.rep (yonedaEquiv.symm p.value) d).trans (hY d p).symm).trans
      (exists_comp_ι_eq_iff_class_mem B S hS hX (hYo d) p)
  obtain ⟨n, hn0, hempty⟩ := exists_pos_forall_pointsMap_notMem_range B S hS hX hφ hgen hgeneric
    (fun d ↦ (hYo d).2) hdeg
  refine ⟨(n : ℤ), fun k _ T e a ↦ ?_⟩
  obtain ⟨p, -, hp⟩ := exists_fieldValuedPoint_degreeGe_iff B S hS hX φ k T e a
  have hnp : ¬ DegreeGe ((BigFppfOver.toScheme B S hS).map
      (hφ.rep.snd (yonedaEquiv.symm p.value))) n := fun h ↦ by
    obtain ⟨y, hy⟩ := class_mem_range_of_degreeGe B S hS hφ.rep p hn0 h
    exact hempty y (hy ▸ (hdeg n p).1 h)
  have := not_not.1 (not_or.1 hnp).1
  have : Etale ((BigFppfOver.toScheme B S hS).map (hφ.rep.snd (yonedaEquiv.symm p.value))) :=
    hφ.property_snd _
  have := QuasiCompact.compactSpace_of_compactSpace (Y := Spec (.of p.carrier))
    ((BigFppfOver.toScheme B S hS).map (hφ.rep.snd (yonedaEquiv.symm p.value)))
  obtain ⟨r, hr⟩ := exists_isFiniteLocallyFreeOfRank_of_etale (k := p.carrier)
    ((BigFppfOver.toScheme B S hS).map (hφ.rep.snd (yonedaEquiv.symm p.value)))
  obtain ⟨r, hrn, hr⟩ := exists_rank_lt_of_degree_ge_zero_of_not_degree_ge
    ((hp 0).2 (.inr ⟨r, r.zero_le, hr⟩)) fun h ↦ hnp ((hp n).1 h)
  exact ⟨_, _, _, r, by exact_mod_cast hrn.le, hr, hφ.rep.isPullback a⟩

end AlgebraicGeometry.Space

end
