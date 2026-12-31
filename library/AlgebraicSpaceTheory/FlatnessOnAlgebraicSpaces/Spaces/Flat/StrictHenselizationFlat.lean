/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Flat/StrictHenselizationQuasiFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.Flat.StrictHenselization
public import SchemeTheory.ProEtaleCohomology.ProEtale.Site.GeometricPointStalk

/-!
# The strict henselization is flat over an étale chart

Let `ȳ` be a geometric point of an algebraic space `Y`.  The strict henselization `Y^{sh}` of `Y` at
`ȳ` is flat over the étale chart through which it is defined, and `ȳ` lifts to it.

## Main definitions

* `AlgebraicGeometry.Space.strictHenselizationLift`: the lift of `ȳ` to `Y^{sh}`.

## Main results

* `AlgebraicGeometry.Space.flat_strictHenselizationSchemeToChart`: `Y^{sh}` is flat over the chosen
  chart.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0CVB
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)
  (ybar : GeometricPoint B S hS Y)

attribute [local instance] pointTopology

/-! ### Flatness -/

/-- The strict henselization `Y^{sh}` is flat over the chosen étale chart. -/
theorem flat_strictHenselizationSchemeToChart :
    Flat (strictHenselizationSchemeToChart hY ybar) :=
  (weaklyEtale_strictHenselizationToBase _ _ _ _).flat

/-! ### The lift of the geometric point -/

/-- The lift of `ȳ` to `Y^{sh}`, as a morphism of the site from the spectrum of the field of `ȳ`. -/
def strictHenselizationLift : ybar.val.siteObject ⟶ strictHenselizationObj hY ybar :=
  siteHomMk B S hS (geometricPointToStrictHenselization (strictHenselizationSite hY ybar)
      (strictHenselizationChart hY ybar) (contains_strictHenselizationSite hY ybar)
      (strictHenselizationChartPoint hY ybar)) (by
    change _ ≫ strictHenselizationSchemeToChart hY ybar ≫
      B.inclusion.map (strictHenselizationNbhd hY ybar).chart.obj.left.hom = _
    rw [← Category.assoc, geometricPointToStrictHenselization_comp]
    change B.inclusion.map (strictHenselizationNbhd hY ybar).point.left ≫ _ = _
    rw [← B.inclusion.map_comp]
    exact congrArg B.inclusion.map (Over.w (strictHenselizationNbhd hY ybar).point))

/-- The lift of `ȳ` to `Y^{sh}` maps to its lift to the chosen étale chart. -/
theorem strictHenselizationLift_comp_toChart :
    strictHenselizationLift hY ybar ≫ strictHenselizationToChart hY ybar =
      (strictHenselizationNbhd hY ybar).point := by
  refine BigFppfOver.map_toScheme_injective B S hS ((Functor.map_comp _ _ _).trans ?_)
  exact geometricPointToStrictHenselization_comp _ _ _ _

/-- The lift of `ȳ` to `Y^{sh}`, as a field-valued point. -/
def strictHenselizationLiftPoint :
    FieldValuedPoint B S hS (yoneda.obj (strictHenselizationObj hY ybar)) where
  carrier := ybar.val.carrier
  contained := ybar.val.contained
  toBase := ybar.val.toBase
  value := strictHenselizationLift hY ybar

end AlgebraicGeometry.Space

end
