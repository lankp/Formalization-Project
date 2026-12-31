/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleImmersionReduction/EventualGeneration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackRatio.Comparison
public import SchemeTheory.MorphismsOfSchemes.AmpleImmersionReduction.Basic
public import SchemeTheory.MorphismsOfSchemes.AmplePullback.Restriction
public import SchemeTheory.MorphismsOfSchemes.HProjective.AffineBase
public import SchemeTheory.MorphismsOfSchemes.ProjectiveSpace.AmpleTwistingSheaf
public import SchemeTheory.PropertiesOfSchemes.AmpleLocalGeneration.FromExtension
public import SchemeTheory.PropertiesOfSchemes.AmpleQuasiAffinePullback.Basic

/-!
# The pullback of `𝒪(1)` under the morphism of a generating family

## Main results

* `DCAG.AmpleImmersionReduction.twistPullback`: the morphism `X ⟶ ℙⁿ_S` given by a generating family
  of global sections of an invertible module `ℳ` pulls `𝒪(1)` back to `ℳ`.

## References

* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Ample DCAG.AmpleProjectiveImmersion

universe u

namespace DCAG.AmpleImmersionReduction

/-- The morphism `X ⟶ ℙⁿ_S` given by a generating family of global sections of an invertible module
`ℳ` pulls `𝒪(1)` back to `ℳ` ([Stacks, Tag 01NE]). -/
theorem twistPullback {X S : Scheme.{u}} (f : X ⟶ S) : TwistPullback f :=
  DCAG.TwistPullbackChart.twistPullback_of_atUniverse
    DCAG.TwistPullbackPinned.twistPullbackAtUniverse f

end DCAG.AmpleImmersionReduction
