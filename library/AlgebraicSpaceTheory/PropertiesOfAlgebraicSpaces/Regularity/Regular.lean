/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange
public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineEtaleDescent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Different.Support.EtaleDiscreteFibres
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresFiniteDecent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreConditions
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import SchemeTheory.ConstructionsOfSchemes.RelativeDifferentialStalk.PullbackMono
public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Sober
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericPointsFiniteComponents
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Specializations
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonableImpliesReasonable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ZariskiLocallyQuasiSeparatedVeryReasonable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RegularLocalRings
public import SchemeTheory.Descent.SchemeProperty.Regular
public import SchemeTheory.PropertiesOfSchemes.StalkSpecialization
import Preliminaries.Tags.Attribute

/-!
# The regular locus of an algebraic space

The locus of points of a decent algebraic space at which it is regular is stable under
generalization ([GL26b, Remark 5.5]); a Noetherian algebraic space is regular exactly when it is
regular at its closed points.

## Main results

* `DCAG.AlgebraicSpace.isDecentSpace_of_isNoetherianSpace`: a Noetherian algebraic space is
  decent (Stacks 03JX).
* `DCAG.AlgebraicSpace.isRegularAt_of_specializes`: a generalization of a regular point is regular
  (Remark 5.5).
* `DCAG.AlgebraicSpace.isRegularSpace_iff_forall_isRegularAt`: an étale-locally Noetherian
  algebraic space is regular exactly when it is regular at every point.
* `DCAG.AlgebraicSpace.isRegularSpace_iff_forall_isClosedPt`: a Noetherian algebraic space
  is regular exactly when it is regular at every closed point.

## Implementation notes

Regularity at a point is AxiomMath's `AlgebraicGeometry.Space.IsRegularAt` (Stacks 0AH9): the
local rings of the étale charts above the point are regular.  The étale local ring
$\mathcal{O}_{X,\overline{x}}$ of the source is the strict henselization of these local rings, and
a Noetherian local ring is regular exactly when its strict henselization is (Stacks 06LN), so the
two readings agree.

## References

* [GL26b] E. Guisado Villalgordo, P. Lank, *Remarks on Fourier–Mukai invariances*.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 005E, 03JX, 03K2, 03K6, 06LN, 0AFS,
  0AH9.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **A Noetherian algebraic space is decent** (Stacks 03JX): it is quasi-separated, hence very
reasonable, reasonable and decent (AxiomMath's
`AlgebraicGeometry.Space.isVeryReasonableSpace_of_isAbsolutelyZariskiLocallyQuasiSeparated`,
`AlgebraicGeometry.Space.isReasonableSpace_of_isVeryReasonableSpace` and
`AlgebraicGeometry.Space.isDecentSpace_of_isReasonableSpace`). -/
theorem isDecentSpace_of_isNoetherianSpace
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) : IsDecentSpace B S hS X.1 :=
  isDecentSpace_of_isReasonableSpace B S hS X.2
    (isReasonableSpace_of_isVeryReasonableSpace B S hS X.1 X.2
      (isVeryReasonableSpace_of_isAbsolutelyZariskiLocallyQuasiSeparated B S hS
        X.1 X.2
        (isAbsolutelyZariskiLocallyQuasiSeparated_of_isAbsolutelyQuasiSeparated B S hS X.1
          X.2 hX.2.1)))

/-- **Remark 5.5** (`rmk:regular_locus_generalization`).  The locus of points of a decent
algebraic space `X` at which `X` is regular is stable under generalization: if `x ⤳ x'` and `X`
is regular at `x'`, then `X` is regular at `x`.

Source statement: Let $X$ be a Noetherian algebraic space.  Recall that the locus of
$x\in |X|$ for which the étale local ring $\mathcal{O}_{X,\overline{x}}$ is regular is stable
under generalization.

The statement assumes `X` decent in place of Noetherian; a Noetherian algebraic space is decent
(`isDecentSpace_of_isNoetherianSpace`), so it implies the printed one. Regularity at a point is
`AlgebraicGeometry.Space.IsRegularAt`: the local rings of the étale charts above the point are
regular. The étale local ring is the strict henselization of such a local ring, and a Noetherian
local ring is regular if and only if its strict henselization is. The specialization lifts to an
étale chart (`AlgebraicGeometry.Space.exists_specializes_pointsMap_eq_of_isEtale`), where the local
ring at the generalization is a localization of the regular local ring at the specialization, hence
regular. -/
@[paper GL26b "rmk:regular_locus_generalization"]
theorem isRegularAt_of_specializes {X : AlgebraicSpaces B S hS} (hX : IsDecentSpace B S hS X.1)
    {x x' : Pts X} (h : x ⤳ x') (hx' : IsRegularAt B S hS X.1 x') : IsRegularAt B S hS X.1 x := by
  obtain ⟨U, a, hsurj, het⟩ := X.2.exists_atlas
  obtain ⟨w, hw⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS X.1 X.2 U a).mp hsurj x'
  have hfin := hasFiniteChartFibersAtEveryPoint_of_hasFiniteChartAndRelationFibers B S hS X.1
    ((isDecentSpace_iff_hasFiniteChartAndRelationFibersAtEveryPoint B S hS X.1 X.2).mp hX)
  obtain ⟨w', hw'w, hw'⟩ :=
    exists_specializes_pointsMap_eq_of_isEtale B S hS h (hfin x) U a het w hw
  obtain ⟨q, rfl⟩ := Quot.exists_rep w
  obtain ⟨q', rfl⟩ := Quot.exists_rep w'
  have hq : IsRegularLocalRing (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk
      (schemePoint B S hS U q)) := hx' U a het q hw
  have hspec : schemePoint B S hS U q' ⤳ schemePoint B S hS U q :=
    hw'w.map (schemePointsHomeomorph B S hS U).continuous
  exact (isRegularAt_iff_exists_etale_chart B S hS X.1 X.2 x).mpr
    ⟨U, a, het, q', hw', Scheme.isRegularLocalRing_stalk_of_specializes hspec⟩

/-- **Regularity is pointwise.**  An algebraic space all of whose étale charts may be taken
locally Noetherian is regular (Stacks 0AH9) exactly when it is regular at every point. -/
theorem isRegularSpace_iff_forall_isRegularAt {X : AlgebraicSpaces B S hS}
    (hN : HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T)) :
    IsRegularSpace X ↔ ∀ x : Pts X, IsRegularAt B S hS X.1 x := by
  constructor
  · rintro ⟨U, a, hsurj, het, hreg⟩ x
    obtain ⟨w, hw⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS X.1 X.2 U a).mp hsurj x
    obtain ⟨q, rfl⟩ := Quot.exists_rep w
    exact (isRegularAt_iff_exists_etale_chart B S hS X.1 X.2 x).mpr
      ⟨U, a, het, q, hw, ((isRegular_iff_regular_stalks _).mp hreg).2 _⟩
  · intro h
    obtain ⟨U, a, hsurj, het, hnoeth⟩ := hN
    refine ⟨U, a, hsurj, het, (isRegular_iff_regular_stalks _).mpr ⟨hnoeth, fun u ↦ ?_⟩⟩
    obtain ⟨q, hq⟩ := Quot.exists_rep ((schemePointsHomeomorph B S hS U).symm u)
    have hu : schemePoint B S hS U q = u := by
      rw [← pointsToScheme_class, ← schemePointsHomeomorph_apply]
      exact (congrArg _ hq).trans ((schemePointsHomeomorph B S hS U).apply_symm_apply u)
    rw [← hu]
    exact h _ U a het q rfl

/-- **Regularity is tested at closed points.**  A Noetherian algebraic space is regular exactly
when it is regular at each closed point of `|X|`: every point specializes to a closed point
(`|X|` is quasi-compact and Kolmogorov, Stacks 03K6 and 005E), and regularity passes to
generalizations (`isRegularAt_of_specializes`). -/
theorem isRegularSpace_iff_forall_isClosedPt
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) :
    IsRegularSpace X ↔ ∀ p : Pts X, IsClosedPt p → IsRegularAt B S hS X.1 p := by
  rw [isRegularSpace_iff_forall_isRegularAt hX.2.2]
  refine ⟨fun h p _ ↦ h p, fun h x ↦ ?_⟩
  have hdec := isDecentSpace_of_isNoetherianSpace hX
  have := compactSpace_points_of_isQuasiCompactSpace B S hS X.2 hX.1
  have := t0Space_points_of_isDecentSpace B S hS X.2 hdec
  obtain ⟨p, hp, hpc⟩ := (isClosed_closure (s := {x})).exists_closed_singleton
    ⟨x, subset_closure rfl⟩
  exact isRegularAt_of_specializes hdec (specializes_iff_mem_closure.mpr hp) (h p hpc)

end DCAG.AlgebraicSpace
