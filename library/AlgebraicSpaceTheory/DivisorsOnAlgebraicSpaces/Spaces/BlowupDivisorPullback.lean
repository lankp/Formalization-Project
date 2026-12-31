/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BlowupDivisorPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupFinality
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupFlatBaseChange
import SchemeTheory.Divisors.ReesSituationComparison
import SchemeTheory.Divisors.Transform.RegularPullback

/-!
# Effective Cartier divisors pull back along blowups of algebraic spaces

Let `b : X' ⟶ X` be a blowup of an algebraic space in a closed subspace. The inverse image along `b`
of every effective Cartier divisor on `X` is an effective Cartier divisor on `X'`.

## Main results

* `AlgebraicGeometry.Space.isPullbackDefined_blowUpAlongHom`: the assertion for the constructed
  blowup.
* `AlgebraicGeometry.Space.isPullbackDefined_of_isBlowupAlong`: the assertion for every blowup.

## References

* [Stacks Project, Tag 085X](https://stacks.math.columbia.edu/tag/085X)
* [Stacks Project, Tag 0809](https://stacks.math.columbia.edu/tag/0809)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace DCAG.Blowup

/-- The inverse image of an effective Cartier divisor on a scheme `X` along the relative `Proj` of
the Rees algebra of a quasi-coherent sheaf of ideals is an effective Cartier divisor. -/
theorem isEffectiveCartierDivisor_comap_relativeProjToBase {X : Scheme.{u}}
    (I D : X.IdealSheafData) (hD : DCAG.Divisors.IsEffectiveCartierDivisor D) :
    DCAG.Divisors.IsEffectiveCartierDivisor
      (D.comap (DCAG.RelativeProj.Situation.relativeProjToBase
        (DCAG.Blowup.reesSituation I))) := by
  rw [← reesSituationBlowUpIso_hom_blowUpToBase I, Scheme.IdealSheafData.comap_comp]
  exact DCAG.Divisors.isPullbackDefined_of_flat (reesSituationBlowUpIso I).hom
    (D.comap (AlgebraicGeometry.blowUpToBase I))
    (AlgebraicGeometry.isPullbackDefined_blowUpToBase I D hD)

end DCAG.Blowup

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Invariance under isomorphisms over the base -/

/-- Whether the inverse image of a closed subspace of `X` is an effective Cartier divisor depends
only on the isomorphism class of the space over `X`. -/
theorem isPullbackDefined_of_iso_over {X Y Y' : AlgebraicSpaces B S hS} (e : Y ≅ Y')
    {f : Y ⟶ X} {g : Y' ⟶ X} (he : e.hom ≫ g = f) (D : ClosedSubspaces B S hS X.1)
    (hD : IsPullbackDefined B S hS g D) :
    IsPullbackDefined B S hS f D := by
  have hpull : IsPullbackDefined B S hS e.hom (preimageClosedSubspace g D) :=
    isPullbackDefined_of_isFlat B S hS e.hom _ hD
      (isFlat_of_isEtale B S hS (isEtale_of_isIso B S hS e.hom.hom))
  refine isEffectiveCartierDivisor_of_subfunctor_eq ?_ hpull
  change D.1.preimage f.hom = (D.1.preimage g.hom).preimage e.hom.hom
  rw [← Subfunctor.preimage_comp D.1 e.hom.hom g.hom,
    ← ObjectProperty.FullSubcategory.comp_hom, he]

/-! ### Pullback along a blowup -/

variable {X : AlgebraicSpaces B S hS}
  (Z : ClosedSubspaces B S hS X.obj) (P : Presentation B S hS X.obj X.property)
  (hcU : B.Contains (reesChartSituation (centreIdeal Z)
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P).relativeProj)
  (hcR : B.Contains (reesRelationSituation (centreIdeal Z)
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P).relativeProj)
  (heq : CategoryTheory.IsEquivalenceRelation
      ((Over.post B.inclusion).map (reesProjTarget (centreIdeal Z)
        (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P hcU hcR))
      ((Over.post B.inclusion).map (reesProjSource (centreIdeal Z)
        (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P hcU hcR)))
  (hcRR : B.Contains (reesDoubleSituation (centreIdeal Z)
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P).relativeProj)

/-- The ideal sheaf of the inverse image of an effective Cartier divisor on the chart `P_U` of the
blowup is an effective Cartier divisor. -/
private theorem isEffectiveCartierDivisor_ker_rep_snd_chart (D : ClosedSubspaces B S hS X.obj)
    (hD : IsEffectiveCartierDivisor B S hS X D) :
    DCAG.Divisors.IsEffectiveCartierDivisor ((BigFppfOver.toScheme B S hS).map
      ((preimageClosedSubspace (blowUpAlongHom Z P hcU hcR heq) D).2.2.rep.snd
        (reesGlueingData (centreIdeal Z)
        (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P hcU hcR heq).chart)).ker := by
  set d := (reesGlueingData (centreIdeal Z)
        (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P hcU hcR heq)
  have hker : ((BigFppfOver.toScheme B S hS).map
        ((preimageClosedSubspace (blowUpAlongHom Z P hcU hcR heq) D).2.2.rep.snd d.chart)).ker =
      ((BigFppfOver.toScheme B S hS).map (D.2.2.rep.snd (d.chart ≫ d.toBase))).ker :=
    schemeKer_snd_preimage B S hS (blowUpAlongHom Z P hcU hcR heq) D
      ⟨CostructuredArrow.mk d.chart, d.chart_etale⟩
  rw [hker, d.chart_comp_toBase, schemeKer_snd_comp B S hS D d.presentation.toSpace d.projChartHom]
  exact DCAG.Blowup.isEffectiveCartierDivisor_comap_relativeProjToBase _ _
    ((isSchemeEffectiveCartierPullback_iff B S hS X D d.presentation.U d.presentation.toSpace).1
      (hasEffectiveCartierEtalePullbacks_of_isEffectiveCartier B S hS X D hD d.presentation.U
        d.presentation.toSpace (isEtale_of_presheaf_etale B S hS d.presentation.etale)))

/-- The inverse image of an effective Cartier divisor `D` on `X` along the blowup of `X` in `Z` is
an effective Cartier divisor. -/
@[stacks 085X "for the constructed blowup"]
theorem isPullbackDefined_blowUpAlongHom (D : ClosedSubspaces B S hS X.obj)
    (hD : IsEffectiveCartierDivisor B S hS X D) :
    IsPullbackDefined B S hS (blowUpAlongHom Z P hcU hcR heq) D := by
  set d := (reesGlueingData (centreIdeal Z)
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P hcU hcR heq)
  obtain ⟨R, j, e, hmap, hran⟩ :=
    (ker_eq_iff_exists_closedSubschemePresentation B S hS (blowUpAlong Z P hcU hcR heq)
      (preimageClosedSubspace (blowUpAlongHom Z P hcU hcR heq) D) d.projChart d.chart _).1 rfl
  exact isEffectiveCartierDivisor_of_hasEffectiveCartierEtaleCover B S hS _ _
    ⟨d.projChart, d.chart, isEtale_of_presheaf_etale B S hS d.chart_etale,
      isSurjective_of_presheafSurjective B S hS d.chart d.chart_surjective, _, R, j, e,
      isEffectiveCartierDivisor_ker_rep_snd_chart Z P hcU hcR heq D hD, hmap, hran⟩

include P hcU hcR hcRR in
/-- Let `b : X' ⟶ X` be a blowup of an algebraic space `X` in a closed subspace. Then the inverse
image along `b` of every effective Cartier divisor on `X` is an effective Cartier divisor on
`X'`. -/
@[stacks 085X]
theorem isPullbackDefined_of_isBlowupAlong {X' : AlgebraicSpaces B S hS} {b : X' ⟶ X}
    (hb : IsBlowupAlong B S hS Z b) (D : ClosedSubspaces B S hS X.obj)
    (hD : IsEffectiveCartierDivisor B S hS X D) :
    IsPullbackDefined B S hS b D := by
  obtain ⟨e, he⟩ := hb.exists_iso (isBlowupAlong_blowUpAlongHom' Z P hcU hcR hcRR)
  exact isPullbackDefined_of_iso_over e he D
    (isPullbackDefined_blowUpAlongHom Z P hcU hcR
      (isEquivalenceRelation_post_reesProj (centreIdeal Z)
        (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P hcU hcR hcRR) D hD)

end AlgebraicGeometry.Space

end
