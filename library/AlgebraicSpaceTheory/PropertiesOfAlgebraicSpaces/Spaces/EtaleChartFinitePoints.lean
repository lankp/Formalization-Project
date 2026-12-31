/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleChartFinitePoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Monomorphisms
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Fibre

/-!
# Finite fibres of a quasi-compact étale chart

## Main results

* `AlgebraicGeometry.finite_of_etale_of_subsingleton`: a quasi-compact scheme that is étale over a
  scheme with at most one point is finite as a set.
* `AlgebraicGeometry.Space.finite_fiber_pointsMap_pullback_fst`: the projection `U ×_X U ⟶ U` has
  finite fibres if it is quasi-compact.
* `AlgebraicGeometry.Space.finite_fiber_pointsMap_of_etale_presentation`: an étale chart `U ⟶ X` has
  finite fibres if the projection `U ×_X U ⟶ U` is quasi-compact.

## References

* [Stacks Project, Tag 03IJ](https://stacks.math.columbia.edu/tag/03IJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-! ### Schemes -/

/-- A quasi-compact scheme that is étale over a scheme with at most one point is finite as a set. -/
theorem finite_of_etale_of_subsingleton {A V : Scheme.{u}} (h : A ⟶ V) [Etale h]
    [CompactSpace A] [Subsingleton V] : Finite A := by
  obtain ⟨hft, hlqf⟩ := locallyQuasiFinite_of_etale h
  rcases isEmpty_or_nonempty A with hA | hA
  · exact Finite.of_subsingleton
  · obtain ⟨x₀⟩ := hA
    have hqc : QuasiCompact h := ⟨fun U _ _ ↦ by
      rcases U.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
      · simp
      · have hU : U = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y s ▸ hs
        rw [hU, Set.preimage_univ]
        exact isCompact_univ⟩
    have hfin := finite_setOf_mapsTo_and_quasiFiniteAt h (h x₀)
    have heq : {x : A | h x = h x₀ ∧ quasiFiniteAt h x} = Set.univ :=
      Set.eq_univ_of_forall fun x ↦
        ⟨Subsingleton.elim _ _, (forall_quasiFiniteAt_iff h).mpr ⟨hft, hlqf⟩ x⟩
    rw [heq] at hfin
    exact Set.finite_univ_iff.mp hfin

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Quasi-compactness of a representable algebraic space -/

/-- An étale and quasi-compact morphism to `yoneda.obj U` has finitely many points over a point with
values in a field. -/
private theorem finite_points_pullback_fieldMorphism {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U : BigFppfOver B S hS} (ψ : Z ⟶ yoneda.obj U) (hψ : IsQuasiCompact B S hS ψ)
    (h : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf ψ)
    (p : FieldValuedPoint B S hS (yoneda.obj U)) :
    Finite (points B S hS (yoneda.obj
      (h.rep.pullback (fieldMorphism B S hS (yoneda.obj U) p)))) := by
  have : AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map
      (h.rep.snd (fieldMorphism B S hS (yoneda.obj U) p))) := h.property_snd _
  have : Subsingleton ((BigFppfOver.toScheme B S hS).obj p.siteObject) :=
    inferInstanceAs (Subsingleton (Spec (CommRingCat.of p.carrier)))
  have : Finite ((BigFppfOver.toScheme B S hS).obj p.siteObject) := Finite.of_subsingleton
  have hV : CompactSpace ((BigFppfOver.toScheme B S hS).obj p.siteObject) := Finite.compactSpace
  have hqc : IsQuasiCompactSpace B S hS (pullback (fieldMorphism B S hS (yoneda.obj U) p) ψ) :=
    hψ (yoneda.obj p.siteObject) (isAlgebraicSpace_yoneda B S hS p.siteObject)
      (isQuasiCompactSpace_yoneda_obj B S hS hV) _
  have : CompactSpace ((BigFppfOver.toScheme B S hS).obj
      (h.rep.pullback (fieldMorphism B S hS (yoneda.obj U) p))) :=
    compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS (hqc.of_iso B S hS
      ((IsPullback.of_hasPullback (fieldMorphism B S hS (yoneda.obj U) p) ψ).flip.isoIsPullback
        _ _ (h.rep.isPullback (fieldMorphism B S hS (yoneda.obj U) p))))
  have := finite_of_etale_of_subsingleton ((BigFppfOver.toScheme B S hS).map
    (h.rep.snd (fieldMorphism B S hS (yoneda.obj U) p)))
  exact Finite.of_equiv _ (pointsEquivScheme B S hS _).symm

/-- The projection `U ×_X U ⟶ U` has finite fibres if it is quasi-compact. -/
theorem finite_fiber_pointsMap_pullback_fst {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U : BigFppfOver B S hS} (φ : yoneda.obj U ⟶ X)
    (hφ : IsEtale B S hS φ) (hs : IsQuasiCompact B S hS (pullback.fst φ φ))
    (a₀ : points B S hS (yoneda.obj U)) :
    (pointsMap B S hS (pullback φ φ) (pullback.fst φ φ) ⁻¹' {a₀}).Finite := by
  obtain ⟨p, hp⟩ := Quot.exists_rep a₀
  have h : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (pullback.fst φ φ) :=
    (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback
      (IsPullback.of_hasPullback φ φ).flip (presheaf_etale_of_isEtale B S hS hφ)
  have := finite_points_pullback_fieldMorphism B S hS _ hs h p
  refine Set.Finite.subset (Set.finite_range (pointsMap B S hS _
    (h.rep.fst (fieldMorphism B S hS (yoneda.obj U) p)))) ?_
  intro r hr
  have hr' : pointsMap B S hS (pullback φ φ) (pullback.fst φ φ) r = a₀ := hr
  obtain ⟨w, hw, -⟩ := exists_points_of_isPullback B S hS
    (h.rep.isPullback (fieldMorphism B S hS (yoneda.obj U) p)) r
    ((p.tautological B S hS).class B S hS (yoneda.obj p.siteObject))
    (by rw [hr', FieldValuedPoint.pointsMap_class_tautological]; exact hp.symm)
  exact ⟨w, hw⟩

/-! ### Charts with finitely many points over a point -/

variable (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (U : BigFppfOver B S hS)
    (φ : yoneda.obj U ⟶ X)

/-- An étale chart `U ⟶ X` has finite fibres if the projection `U ×_X U ⟶ U` is quasi-compact. -/
@[stacks 03IJ "fibres of the presenting scheme"]
theorem finite_fiber_pointsMap_of_etale_presentation
    (hφ : IsEtale B S hS φ) (hs : IsQuasiCompact B S hS (pullback.fst φ φ))
    (_ht : IsQuasiCompact B S hS (pullback.snd φ φ)) (x : points B S hS X) :
    (pointsMap B S hS (yoneda.obj U) φ ⁻¹' {x}).Finite := by
  rcases Set.eq_empty_or_nonempty (pointsMap B S hS (yoneda.obj U) φ ⁻¹' {x}) with
    hempty | ⟨a₀, ha₀⟩
  · rw [hempty]
    exact Set.finite_empty
  · have ha₀' : pointsMap B S hS (yoneda.obj U) φ a₀ = x := ha₀
    refine Set.Finite.subset
      ((finite_fiber_pointsMap_pullback_fst B S hS φ hφ hs a₀).image
        (pointsMap B S hS (pullback φ φ) (pullback.snd φ φ))) ?_
    intro a ha
    have ha' : pointsMap B S hS (yoneda.obj U) φ a = x := ha
    obtain ⟨r, hr1, hr2⟩ := exists_points_of_isPullback B S hS
      (IsPullback.of_hasPullback φ φ) a₀ a (by rw [ha₀', ha'])
    exact ⟨r, hr1, hr2⟩

end Space

end AlgebraicGeometry

end
