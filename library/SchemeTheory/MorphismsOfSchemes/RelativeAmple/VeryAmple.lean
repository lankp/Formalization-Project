/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeAmple/VeryAmple.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.TwistFlatness.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjTwistQuotient.Basic
public import Preliminaries.SheavesOfModules.ProjTwistMono.Trivialized
public import Preliminaries.SheavesOfModules.ProjTwistFunctor.Basic
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import SchemeTheory.ConstructionsOfSchemes.NestedCocycleTail.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistRigidity.Chart
public import SchemeTheory.MorphismsOfSchemes.BasisRoute.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.DegreeOne

/-!
# Relatively very ample modules are relatively ample

* `DCAG.RelativeAmple.isRelativelyAmple_of_isRelativelyVeryAmple`: for a quasi-compact morphism, an
  invertible module that is relatively very ample is relatively ample.

## References

* [Stacks Project, Tag 01VN](https://stacks.math.columbia.edu/tag/01VN)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.RelativeAmple

/-- **Stacks 01VN.** Let `f : X ⟶ S` be a quasi-compact morphism of schemes. An invertible
`𝒪_X`-module that is very ample relative to `f` is ample relative to `f`. -/
@[stacks 01VN]
theorem isRelativelyAmple_of_isRelativelyVeryAmple {X S : Scheme.{u}} (f : X ⟶ S)
    (L : X.Modules) [DCAG.Ample.IsInvertibleModule X L] (hf : QuasiCompact f)
    (hL : DCAG.VeryAmpleTwist.IsRelativelyVeryAmple f L) :
    IsRelativelyAmple f L := by
  obtain ⟨E, _, i, _, hover, ⟨e⟩⟩ := hL
  exact DCAG.RelativeAmpleBasisRoute.isRelativelyAmple_of_isImmersion f L hf _
    (DCAG.VeryAmpleTwist.twistOne E) i hover (DCAG.VeryAmpleTwist.isBasisNonvanishing_twistOne E) e

end DCAG.RelativeAmple

end
