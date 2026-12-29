/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/Coherator/FlatPushforwardCoherator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.CohomologyOfSheaves.Perfect.SupportClosedSubset.AugmentationInvertedByDerivedFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QuasiCoherentPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.FlatPushforward
public import SchemeTheory.PropertiesOfSchemes.QuasiCoherent.Coherator.Grothendieck
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherent.WeakSerre.DerivedComparison
public import Preliminaries.CohomologyOfSheaves.Sheaves.Functors.Module.FlatPullback
public import Preliminaries.SheavesOfModules.Quasicoherent

/-!
# Exactness and commutation properties of pullback, for the coherator comparison

Let `f : X ⟶ Y` be a morphism of schemes. Collected here are the pullback facts that the
comparison of **Stacks 08D8** rests on: pullback of all `𝒪_Y`-modules is additive and, when `f`
is flat, left exact; and pullback commutes with the inclusion of the quasi-coherent modules,
both before and after restricting pushforward.

The comparison itself, `AlgebraicGeometry.flatPushforwardCoheratorIso`, together with the
restricted pullback `AlgebraicGeometry.quasicoherentPullback`, its adjunction
`AlgebraicGeometry.quasicoherentPullbackPushforwardAdjunction` and the coherator adjunction, is
stated in `SchemeTheory.Schemes.QuasiCoherent.Coherator.FlatPullback` and
`DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.FlatPushforward`, whose exactness
statements assume only flatness where these assumed quasi-compactness and quasi-separatedness as
well, and whose comparison takes the derived categories as hypotheses rather than fixing the
standard model. Both are re-exported here.

## Main results

* `AlgebraicGeometry.pullback_additive`: pullback of all `𝒪_Y`-modules is additive, being a
  left adjoint.

## References

* [Stacks Project, Tag 08D8](https://stacks.math.columbia.edu/tag/08D8)
* [Stacks Project, Tag 077P](https://stacks.math.columbia.edu/tag/077P)
* [Stacks Project, Tag 02N4](https://stacks.math.columbia.edu/tag/02N4)
-/
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

/-! ### Pullback of quasi-coherent modules -/

/-- Pullback of all `𝒪_Y`-modules along a morphism of schemes is additive, being a left
adjoint. -/
public theorem pullback_additive {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).Additive :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).left_adjoint_additive

end AlgebraicGeometry

end
