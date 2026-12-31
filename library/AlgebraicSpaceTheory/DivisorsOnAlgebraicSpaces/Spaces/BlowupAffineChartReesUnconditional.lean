/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BlowupAffineChartReesUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupEquivalenceRelationTransitivity
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupFlatBaseChange
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ReesProjBaseChangeComposition
public import SchemeTheory.Divisors.Size.BlowupContains

/-!
# The relative `Proj`s of a blowup lie in the site

The blowup of an algebraic space is glued from the relative `Proj`s of the Rees algebras on the
scheme `U` of an étale presentation, on its relation scheme `R` and on `R ×_U R` (Stacks 085Q).  The
relative `Proj` of a Rees algebra is not larger than its base, so all three lie in the big fppf
site.

## Main results

* `AlgebraicGeometry.Space.contains_relativeProj_reesChartSituation`,
  `AlgebraicGeometry.Space.contains_relativeProj_reesRelationSituation`,
  `AlgebraicGeometry.Space.contains_relativeProj_reesDoubleSituation`: the three relative `Proj`s
  lie in the site.

## References

* [Stacks Project, Tag 085Q](https://stacks.math.columbia.edu/tag/085Q)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The relative `Proj` of the Rees algebra on the scheme of a presentation lies in the site. -/
theorem contains_relativeProj_reesChartSituation {X : AlgebraicSpaces B S hS}
    (N : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (hN : IsCartesianOnAffineCharts N.toSheafOfModules)
    (P : Presentation B S hS X.obj X.property) :
    B.Contains (reesChartSituation N hN P).relativeProj :=
  B.contains_relativeProj_reesSituation P.U.left.property (reesChartIdeal N hN P)

/-- The relative `Proj` of the Rees algebra on the relation scheme of a presentation lies in the
site. -/
theorem contains_relativeProj_reesRelationSituation {X : AlgebraicSpaces B S hS}
    (N : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (hN : IsCartesianOnAffineCharts N.toSheafOfModules)
    (P : Presentation B S hS X.obj X.property) :
    B.Contains (reesRelationSituation N hN P).relativeProj :=
  B.contains_relativeProj_reesSituation P.R.left.property (reesRelationIdeal N hN P)

/-- The relative `Proj` of the Rees algebra on the scheme of composable pairs of a presentation lies
in the site. -/
theorem contains_relativeProj_reesDoubleSituation {X : AlgebraicSpaces B S hS}
    (N : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (hN : IsCartesianOnAffineCharts N.toSheafOfModules)
    (P : Presentation B S hS X.obj X.property) :
    B.Contains (reesDoubleSituation N hN P).relativeProj :=
  B.contains_relativeProj_reesSituation (presentationDouble P).left.property
    (reesDoubleIdeal N hN P)

end AlgebraicGeometry.Space

end
