/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Flat/StrictHenselizationConditions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ElementaryEtaleNeighborhood
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.Flat.SiteMorphisms
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.Flat.StrictHenselizationInSite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatEtaleLocalRing
public import SchemeTheory.TopologiesOnSchemes.Etale.Existence

/-!
# The strict henselization of an algebraic space at a geometric point

The strict henselization `Y^{sh}` of an algebraic space `Y` at a geometric point `ȳ` is the spectrum
of the étale local ring of `Y` at `ȳ`.  This file realizes it in the big fppf site, through an étale
chart of `Y` with a lift of `ȳ`.

## Main definitions

* `AlgebraicGeometry.Space.strictHenselizationObj`: the scheme `Y^{sh}` in the site.
* `AlgebraicGeometry.Space.strictHenselizationToSpace`: the morphism `Y^{sh} ⟶ Y`.
* `AlgebraicGeometry.Space.strictHenselizationClosedPoint`: the closed point of `Y^{sh}`.

## Implementation notes

The étale local ring of `Y` at `ȳ` is a colimit over a category in the next universe.  It is
isomorphic to the strict henselization of an étale chart at a lift of `ȳ`, which lies in the site.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0CVB, 04KF
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)
  (ybar : GeometricPoint B S hS Y)

attribute [local instance] pointTopology

/-! ### The strict henselization in the site -/

/-- An étale chart of `Y` with a lift of `ȳ`, chosen once for all. -/
def strictHenselizationNbhd : SmallEtaleNeighborhood ybar :=
  Classical.choice (nonempty_smallEtaleNeighborhood hY ybar)

/-- The scheme of the chosen étale chart of `Y`. -/
abbrev strictHenselizationChart : Scheme.{u} :=
  neighborhoodChartScheme (strictHenselizationNbhd hY ybar)

/-- The lift of `ȳ` to the chosen étale chart. -/
abbrev strictHenselizationChartPoint :
    _root_.AlgebraicGeometry.GeometricPoint (strictHenselizationChart hY ybar) :=
  chartGeometricPoint (strictHenselizationNbhd hY ybar)

/-- A big étale site that contains the chosen étale chart. -/
def strictHenselizationSite : BigEtaleSite.{u} :=
  haveI := small_single.{u} (strictHenselizationChart hY ybar)
  BigEtaleSite.ofSet {strictHenselizationChart hY ybar}

/-- The big étale site chosen for the étale chart contains the chart. -/
theorem contains_strictHenselizationSite :
    (strictHenselizationSite hY ybar).Contains (strictHenselizationChart hY ybar) :=
  have := small_single.{u} (strictHenselizationChart hY ybar)
  BigEtaleSite.contains_ofSet _ (Set.mem_singleton _)

/-- The scheme `Y^{sh}`: the strict henselization of the chosen étale chart at the lift of `ȳ`. -/
abbrev strictHenselizationScheme : Scheme.{u} :=
  _root_.AlgebraicGeometry.strictHenselization (strictHenselizationSite hY ybar)
    (strictHenselizationChart hY ybar) (contains_strictHenselizationSite hY ybar)
    (strictHenselizationChartPoint hY ybar)

/-- The scheme `Y^{sh}` lies in the big fppf site. -/
theorem contains_strictHenselizationScheme : B.Contains (strictHenselizationScheme hY ybar) :=
  contains_strictHenselization (strictHenselizationNbhd hY ybar).chart.obj.left _
    (contains_strictHenselizationSite hY ybar) (strictHenselizationChartPoint hY ybar)
    ybar.val.contained

/-- The morphism of schemes from `Y^{sh}` to the chosen étale chart. -/
abbrev strictHenselizationSchemeToChart :
    strictHenselizationScheme hY ybar ⟶ strictHenselizationChart hY ybar :=
  _root_.AlgebraicGeometry.strictHenselizationToBase (strictHenselizationSite hY ybar)
    (strictHenselizationChart hY ybar) (contains_strictHenselizationSite hY ybar)
    (strictHenselizationChartPoint hY ybar)

/-- The strict henselization `Y^{sh}` of `Y` at `ȳ`, as an object of the big fppf site. -/
def strictHenselizationObj : BigFppfOver B S hS :=
  siteObject B S hS (contains_strictHenselizationScheme hY ybar)
    (strictHenselizationSchemeToChart hY ybar ≫
      B.inclusion.map (strictHenselizationNbhd hY ybar).chart.obj.left.hom)

/-- The morphism of the site from `Y^{sh}` to the chosen étale chart. -/
def strictHenselizationToChart :
    strictHenselizationObj hY ybar ⟶ (strictHenselizationNbhd hY ybar).chart.obj.left :=
  siteHomMk B S hS (strictHenselizationSchemeToChart hY ybar) rfl

/-- The morphism `Y^{sh} ⟶ Y`. -/
def strictHenselizationToSpace : yoneda.obj (strictHenselizationObj hY ybar) ⟶ Y :=
  yoneda.map (strictHenselizationToChart hY ybar) ≫
    (strictHenselizationNbhd hY ybar).chart.obj.hom

/-- The closed point of `Y^{sh}`. -/
def strictHenselizationClosedPoint : points B S hS (yoneda.obj (strictHenselizationObj hY ybar)) :=
  presheafPoint B S hS (strictHenselizationObj hY ybar)
    (show strictHenselizationScheme hY ybar from IsLocalRing.closedPoint _)
    (B.residueField_spec_contains (contains_strictHenselizationScheme hY ybar) _)

/-- The chosen étale chart is étale over `Y`. -/
theorem isEtale_strictHenselizationNbhd_hom :
    IsEtale B S hS (strictHenselizationNbhd hY ybar).chart.obj.hom :=
  isEtale_of_presheaf_etale B S hS (strictHenselizationNbhd hY ybar).chart.property

end AlgebraicGeometry.Space

end
