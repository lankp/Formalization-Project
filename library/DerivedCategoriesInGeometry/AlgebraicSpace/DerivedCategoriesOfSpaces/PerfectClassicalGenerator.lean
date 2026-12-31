/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/PerfectClassicalGenerator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import Preliminaries.SitesAndSheaves.Simplicial.AbelianLowerShriek.Exact
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectCompactQcqs
public import Preliminaries.DerivedCategories.LocallySmallClassicalGenerator
public import Preliminaries.Tags.StacksAttribute

/-!
# Classical generators of the perfect complexes on an algebraic space

Let `X` be a quasi-compact quasi-separated algebraic space. The compact objects of `D_QCoh(𝒪_X)` are
the perfect ones, and a compact generator generates the compact objects by shifts, sums, extensions
and direct summands. So a perfect generator of `D_QCoh(𝒪_X)` is a classical generator of the perfect
complexes.

## Main results

* `AlgebraicGeometry.Space.triangEnvelope_eq_isPerfect_of_isWeakTriangulatedGenerator`: the theorem.

## References

* [Stacks Project, Tag 0GFC](https://stacks.math.columbia.edu/tag/0GFC)
* [Stacks Project, Tag 09IY](https://stacks.math.columbia.edu/tag/09IY)
* [Stacks Project, Tag 09M8](https://stacks.math.columbia.edu/tag/09M8)
* [Stacks Project, Tag 09SR](https://stacks.math.columbia.edu/tag/09SR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `X` be a quasi-compact quasi-separated algebraic space and `G` a perfect generator of
`D_QCoh(𝒪_X)`. The closure of `G` in `D_QCoh(𝒪_X)` under shifts, finite direct sums, extensions and
direct summands consists of the perfect complexes. -/
@[stacks 0GFC]
theorem triangEnvelope_eq_isPerfect_of_isWeakTriangulatedGenerator (X : AlgebraicSpaces B S hS)
    (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (G : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (hG : (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect G.obj)
    (hgen : (ObjectProperty.singleton G).IsWeakTriangulatedGenerator) :
    (ObjectProperty.singleton G).triangEnvelope =
      fun E => (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect E.obj := by
  have := isGrothendieckAbelian_modules_ringUniverse B S hS X.1 X.2
  have := enoughInjectives_modules_ringUniverse B S hS X.1 X.2
  have := hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS X.1 X.2
  have : IsCompactObject.{u} G := (isCompactObject_iff_isPerfect X hqc hqs G).2 hG
  exact ObjectProperty.triangEnvelope_singleton_eq_of_isCompactObject_iff_of_locallySmall G hgen _
    (isCompactObject_iff_isPerfect X hqc hqs)

end AlgebraicGeometry.Space

end
