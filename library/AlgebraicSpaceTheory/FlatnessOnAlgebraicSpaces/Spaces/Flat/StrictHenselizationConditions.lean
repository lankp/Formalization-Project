/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Flat/StrictHenselizationConditions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.Flat.StrictHenselizationImpurity
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatEtaleLocalRing
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselizationComponentLift
public import SchemeTheory.TopologiesOnSchemes.Etale.Existence

/-!
# The four conditions of Stacks 0CVB

In Situation 0CV6 let `ȳ` be a geometric point of `Y`. This file builds the strict henselization
`Y^{sh} = Spec 𝒪_{Y, ȳ}` as a test scheme of the site, together with its canonical morphism to
`Y` and its closed point, and states the four conditions of Stacks 0CVB in terms of it.

## Main definitions

* `AlgebraicGeometry.Space.strictHenselizationObj`: `Y^{sh}`, the spectrum of the étale local ring
  of a chosen étale chart of `Y` at the geometric point the chart carries. By Stacks 04KF this
  ring is the étale local ring `𝒪_{Y, ȳ}`
  (`AlgebraicGeometry.Space.strictHenselizationEquivEtaleLocalRing`).
* `AlgebraicGeometry.Space.strictHenselizationToSpace`: the canonical morphism `Y^{sh} ⟶ Y`.
* `AlgebraicGeometry.Space.strictHenselizationClosedPoint`: the closed point of `Y^{sh}`, the
  image of the canonical lift of `ȳ`.

## Implementation notes

The étale local ring of Stacks 04KG is a colimit over a category one universe above the schemes
of the site, so its spectrum is not a test scheme. Stacks 04KF identifies it with the strict
henselization of any étale chart at the geometric point the chart carries, which does live in the
site's universe; `Y^{sh}` is that spectrum, for a chart chosen once for all and an auxiliary big
étale site containing it. It lies in the big fppf site by
`AlgebraicGeometry.Space.contains_strictHenselization`, because the field of a geometric point of
an algebraic space is small for the site.

Condition (2) is stated as the existence of a relative associated point of `ℱ^{sh}` which does
**not** specialize into the closed fibre: the source's printed condition (2) is the negation of
(1), (3) and (4), and is corrected as in the note of the statement of record for Stacks 0CVB. Its
relative assassin is the relative weak assassin of Stacks 0CV0, as in Stacks 0CV8.

## References

* [Stacks Project, Tag 0CVB](https://stacks.math.columbia.edu/tag/0CVB)
* [Stacks Project, Tag 04KF](https://stacks.math.columbia.edu/tag/04KF)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)
  (ybar : GeometricPoint B S hS Y)

attribute [local instance] pointTopology

/-- Pullbacks of presheaves on the big fppf site (instance search times out without this
shortcut). -/
local instance (priority := high) hasPullback_presheaf_StrictHenselizationConditions
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

/-! ### The strict henselization as a test scheme -/

/-- The étale chart of `Y` through which `Y^{sh}` is computed, with its lift of `ȳ`. -/
def strictHenselizationNbhd : SmallEtaleNeighborhood ybar :=
  Classical.choice (nonempty_smallEtaleNeighborhood hY ybar)

/-- The scheme of the chosen chart. -/
abbrev strictHenselizationChart : Scheme.{u} :=
  neighborhoodChartScheme (strictHenselizationNbhd hY ybar)

/-- The geometric point of the chosen chart induced by `ȳ`. -/
abbrev strictHenselizationChartPoint :
    _root_.AlgebraicGeometry.GeometricPoint (strictHenselizationChart hY ybar) :=
  chartGeometricPoint (strictHenselizationNbhd hY ybar)

/-- An auxiliary big étale site containing the chosen chart. -/
def strictHenselizationSite : BigEtaleSite.{u} :=
  haveI := small_single.{u} (strictHenselizationChart hY ybar)
  BigEtaleSite.ofSet {strictHenselizationChart hY ybar}

/-- The auxiliary big étale site contains the chosen chart. -/
theorem contains_strictHenselizationSite :
    (strictHenselizationSite hY ybar).Contains (strictHenselizationChart hY ybar) :=
  have := small_single.{u} (strictHenselizationChart hY ybar)
  BigEtaleSite.contains_ofSet _ (Set.mem_singleton _)

/-- The scheme `Y^{sh}`: the strict henselization of the chosen chart at the induced geometric
point, in the sense of Stacks 03PS. -/
abbrev strictHenselizationScheme : Scheme.{u} :=
  _root_.AlgebraicGeometry.strictHenselization (strictHenselizationSite hY ybar)
    (strictHenselizationChart hY ybar) (contains_strictHenselizationSite hY ybar)
    (strictHenselizationChartPoint hY ybar)

/-- `Y^{sh}` lies in the big fppf site: the field of the geometric point does. -/
theorem contains_strictHenselizationScheme : B.Contains (strictHenselizationScheme hY ybar) :=
  contains_strictHenselization (strictHenselizationNbhd hY ybar).chart.obj.left _
    (contains_strictHenselizationSite hY ybar) (strictHenselizationChartPoint hY ybar)
    ybar.val.contained

/-- The canonical morphism of schemes `Y^{sh} ⟶ V` to the chosen chart. -/
abbrev strictHenselizationSchemeToChart :
    strictHenselizationScheme hY ybar ⟶ strictHenselizationChart hY ybar :=
  _root_.AlgebraicGeometry.strictHenselizationToBase (strictHenselizationSite hY ybar)
    (strictHenselizationChart hY ybar) (contains_strictHenselizationSite hY ybar)
    (strictHenselizationChartPoint hY ybar)

/-- **`Y^{sh} = Spec 𝒪_{Y, ȳ}`, as a test scheme.** -/
def strictHenselizationObj : BigFppfOver B S hS :=
  BigFppfOver.mk B S hS (contains_strictHenselizationScheme hY ybar)
    (strictHenselizationSchemeToChart hY ybar ≫
      B.inclusion.map (strictHenselizationNbhd hY ybar).chart.obj.left.hom)

/-- The canonical morphism `Y^{sh} ⟶ V` of the site. -/
def strictHenselizationToChart :
    strictHenselizationObj hY ybar ⟶ (strictHenselizationNbhd hY ybar).chart.obj.left :=
  siteHomMk B S hS (strictHenselizationSchemeToChart hY ybar) rfl

/-- **The canonical morphism `Y^{sh} ⟶ Y`.** -/
def strictHenselizationToSpace : yoneda.obj (strictHenselizationObj hY ybar) ⟶ Y :=
  yoneda.map (strictHenselizationToChart hY ybar) ≫
    (strictHenselizationNbhd hY ybar).chart.obj.hom

/-- **The closed point `ȳ` of `Y^{sh}`**, as a point of the presheaf it represents. -/
def strictHenselizationClosedPoint : points B S hS (yoneda.obj (strictHenselizationObj hY ybar)) :=
  presheafPoint B S hS (strictHenselizationObj hY ybar)
    (show strictHenselizationScheme hY ybar from IsLocalRing.closedPoint _)
    (B.residueField_spec_contains (contains_strictHenselizationScheme hY ybar) _)

/-- The chosen chart is étale over `Y`. -/
theorem isEtale_strictHenselizationNbhd_hom :
    IsEtale B S hS (strictHenselizationNbhd hY ybar).chart.obj.hom :=
  isEtale_of_presheaf_etale B S hS (strictHenselizationNbhd hY ybar).chart.property

end AlgebraicGeometry.Space

end
