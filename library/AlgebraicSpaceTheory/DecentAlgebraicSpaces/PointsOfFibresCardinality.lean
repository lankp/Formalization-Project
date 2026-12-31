/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/PointsOfFibresCardinality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Conditions
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartFinitePoints

/-!
# Finite fibres of an étale chart over a quasi-compact point

## Main results

* `AlgebraicGeometry.Space.finite_fibre_pointsMap_of_isQuasiCompact_fieldMorphism`: a quasi-compact
  étale chart has a finite fibre over a point represented by a quasi-compact morphism `Spec k ⟶ Y`
* `AlgebraicGeometry.Space.hasFiniteChartFibersAtEveryPoint_of_isDecentSpace`: the étale charts of a
  decent algebraic space by affine schemes have finite fibres

## References

* [Stacks Project, Tag 03IJ](https://stacks.math.columbia.edu/tag/03IJ)
* [Stacks Project, Tag 03JX](https://stacks.math.columbia.edu/tag/03JX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `p` be a field-valued point of `Y` such that `Spec k ⟶ Y` is quasi-compact, and let `V ⟶ Y`
be an étale chart with `V` quasi-compact. The fibre of `|V| → |Y|` over the point represented by `p`
is finite. -/
theorem finite_fibre_pointsMap_of_isQuasiCompact_fieldMorphism
    (p : FieldValuedPoint B S hS Y) (hp : IsQuasiCompact B S hS (fieldMorphism B S hS Y p))
    {V : BigFppfOver B S hS} (hV : CompactSpace ((BigFppfOver.toScheme B S hS).obj V))
    (φ : yoneda.obj V ⟶ Y)
    (hφ : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ) :
    (pointsMap B S hS (yoneda.obj V) φ ⁻¹' {p.class B S hS Y}).Finite := by
  have sq := hφ.rep.isPullback (fieldMorphism B S hS Y p)
  have hetale : AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map
      (hφ.rep.snd (fieldMorphism B S hS Y p))) := hφ.property_snd _
  have hsub : Subsingleton ((BigFppfOver.toScheme B S hS).obj p.siteObject) :=
    inferInstanceAs (Subsingleton (Spec (CommRingCat.of p.carrier)))
  have hqcs : IsQuasiCompactSpace B S hS (pullback φ (fieldMorphism B S hS Y p)) :=
    hp (yoneda.obj V) (isAlgebraicSpace_yoneda B S hS V)
      (isQuasiCompactSpace_yoneda_obj B S hS hV) _
  have hcpt : CompactSpace ((BigFppfOver.toScheme B S hS).obj
      (hφ.rep.pullback (fieldMorphism B S hS Y p))) :=
    compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS
      (hqcs.of_iso B S hS
        ((IsPullback.of_hasPullback φ (fieldMorphism B S hS Y p)).isoIsPullback _ _ sq))
  have hfin : Finite ((BigFppfOver.toScheme B S hS).obj
      (hφ.rep.pullback (fieldMorphism B S hS Y p))) :=
    finite_of_etale_of_subsingleton ((BigFppfOver.toScheme B S hS).map
      (hφ.rep.snd (fieldMorphism B S hS Y p)))
  have hpts : Finite (points B S hS
      (yoneda.obj (hφ.rep.pullback (fieldMorphism B S hS Y p)))) :=
    Finite.of_equiv _ (pointsEquivScheme B S hS _).symm
  exact (Set.finite_range _).subset (range_pointsMap_of_isPullback B S hS sq).ge

/-- Every étale chart of a decent algebraic space by an affine scheme has finite fibres over the
points of the space. -/
theorem hasFiniteChartFibersAtEveryPoint_of_isDecentSpace (hY : IsDecentSpace B S hS Y) :
    HasFiniteChartFibersAtEveryPoint B S hS Y := by
  intro x V hV φ hφ
  obtain ⟨p, hpx, -, hpqc⟩ := hY x
  have hcpt : CompactSpace ((BigFppfOver.toScheme B S hS).obj V) := by
    have : IsAffine ((BigFppfOver.toScheme B S hS).obj V) := hV
    infer_instance
  have := finite_fibre_pointsMap_of_isQuasiCompact_fieldMorphism B S hS p hpqc hcpt φ hφ
  rwa [hpx] at this

end AlgebraicGeometry.Space

end
