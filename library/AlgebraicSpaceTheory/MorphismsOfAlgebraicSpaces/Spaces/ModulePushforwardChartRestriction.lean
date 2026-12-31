/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulePushforwardChartRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackModuleNatIso
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesCompIso
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Mathlib.CategoryTheory.Subterminal
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Preliminaries.SitesAndSheaves.SlicePost.Continuous
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeRestriction

/-!
# Localization of base change on the étale sites

## Main results

* `AlgebraicGeometry.Space.isContinuous_overPost_comparisonFunctor`,
  `AlgebraicGeometry.Space.isContinuous_overPost_spacesBaseChange`: the localizations of the
  comparison functor and of base change are continuous.
* `SheafOfModules.restrictScalars_comp`: restriction of scalars along a composite.

## References

* [Stacks Project, Tag 03CF](https://stacks.math.columbia.edu/tag/03CF)
* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPullback

universe v w u

/-- Restriction of scalars along `a ≫ b` is restriction along `b` followed by restriction along `a`.
-/
theorem SheafOfModules.restrictScalars_comp {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {R R' R'' : Sheaf J RingCat.{w}} (a : R ⟶ R') (b : R' ⟶ R'') :
    SheafOfModules.restrictScalars.{v} b ⋙ SheafOfModules.restrictScalars.{v} a =
      SheafOfModules.restrictScalars.{v} (a ≫ b) :=
  rfl

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- **Stacks 03CF**, for the comparison functor. Its localization at an étale chart `V` is
continuous. -/
instance isContinuous_overPost_comparisonFunctor (Z : AlgebraicSpaces B S hS)
    (V : SmallEtale B S hS Z.1) :
    (Over.post (X := V) (comparisonFunctor B S hS Z)).IsContinuous
      ((SmallEtale.topology B S hS Z.1).over V)
      ((SpacesEtale.topology B S hS Z).over ((comparisonFunctor B S hS Z).obj V)) :=
  haveI := preservesPullbacks_comparisonFunctor B S hS Z
  Functor.isContinuous_overPost _ _ _ V

/-- **Stacks 03CF**, for base change along `f : X ⟶ Y`. Its localization at a space `W` étale over
`Y` is continuous. -/
instance isContinuous_overPost_spacesBaseChange (f : X ⟶ Y) (W : SpacesEtale B S hS Y) :
    (Over.post (X := W) (spacesBaseChange B S hS f).functor).IsContinuous
      ((SpacesEtale.topology B S hS Y).over W)
      ((SpacesEtale.topology B S hS X).over ((spacesBaseChange B S hS f).functor.obj W)) :=
  Functor.isContinuous_overPost _ _ _ W

end AlgebraicGeometry.Space

end
