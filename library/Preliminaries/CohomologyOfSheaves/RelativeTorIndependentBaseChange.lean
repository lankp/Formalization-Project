/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/RelativeTorIndependentBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Preliminaries.CohomologyOfSheaves.BaseChange.TorIndependence.DerivedStalk
public import Preliminaries.CohomologyOfSheaves.Perfect.DerivedStalk.ClosedImmersionPushforward
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChangeTorAmplitude
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.Basic
public import SchemeTheory.MoreOnFlatness.StalkIdealSheaf
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkSpellingFunctorBridge
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsComp
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsRingIso
public import Preliminaries.ModulesOnSites.Sheaf.PullbackStalkMate
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeIndependence.ComparisonEquations
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalkCharacterization
public import Preliminaries.Categories.Adjunction.MateOfUnitSquare
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionUnconditional
public import Preliminaries.DerivedCategories.DerivedCategory.ExactDerivedHomologyComposition
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalkCompositionAssembly
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.SpecFieldDerivedPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.AffinePairLocality
public import Preliminaries.CohomologyOfSheaves.DerivedPushforwardRelative
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.SetTheory.Pullback
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedPullback

/-!
# Base change of relative pseudo-coherence

Let `f : X ⟶ S` be locally of finite type, let `E` be an object of `D(𝒪_X)` which is
`m`-pseudo-coherent relative to `S`, and let `g : S' ⟶ S` be a morphism of schemes. Set
`X' = X ×_S S'`. If `S'` and `X` are Tor independent over `S`, then the derived pullback of `E`
to `X'` is `m`-pseudo-coherent relative to `S'`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.derivedRestrictIsoDerivedPullback`: restriction to an open
  subscheme agrees with derived pullback along the open immersion.

## Implementation notes

The derived categories are the ones provided by `CategoryTheory.HasDerivedCategory.standard`,
which is made a local instance; there is no global instance, so a user of these results makes the
same declaration.

## References

* [The Stacks Project, Lemma 37.59.15 (09UR)](https://stacks.math.columbia.edu/tag/09UR)
* [The Stacks Project, Definition 37.59.2 (09UI)](https://stacks.math.columbia.edu/tag/09UI)
* [The Stacks Project, Lemma 37.59.4 (09UJ)](https://stacks.math.columbia.edu/tag/09UJ)
* [The Stacks Project, Remark 20.28.3 (08HY)](https://stacks.math.columbia.edu/tag/08HY)
* [The Stacks Project, Lemma 20.47.3 (09U7)](https://stacks.math.columbia.edu/tag/09U7)
* [The Stacks Project, Lemma 36.22.9 (0E23)](https://stacks.math.columbia.edu/tag/0E23)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces DCAG.Cohomology.DerivedBaseChange

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

/-! ### Restriction to an open subscheme as a derived pullback -/

namespace Scheme.Modules

/-- Restriction to an open subscheme is isomorphic to the derived pullback along the open
immersion. -/
public def derivedRestrictIsoDerivedPullback {W Z : Scheme.{u}} (j : W ⟶ Z)
    [IsOpenImmersion j] :
    (restrictFunctor j).mapDerivedCategory ≅ derivedPullback j.toLRSHom.toShHom := by
  letI : (pullback j).Additive := Functor.additive_of_iso (restrictFunctorIsoPullback j)
  letI : PreservesFiniteLimits (pullback j) :=
    preservesFiniteLimits_of_natIso (restrictFunctorIsoPullback j)
  letI : PreservesFiniteColimits (pullback j) :=
    preservesFiniteColimits_of_natIso (restrictFunctorIsoPullback j)
  letI : PreservesFiniteLimits
      (RingedSpaceModuleAdjunction.modulePullback j.toLRSHom.toShHom) := by
    change PreservesFiniteLimits (pullback j); infer_instance
  letI : PreservesFiniteColimits
      (RingedSpaceModuleAdjunction.modulePullback j.toLRSHom.toShHom) := by
    change PreservesFiniteColimits (pullback j); infer_instance
  exact DCAG.Cohomology.PerfectComplexTriangles.mapDerivedCategoryIsoOfNatIso
      (restrictFunctor j) (pullback j) (restrictFunctorIsoPullback j) ≪≫
    (AlgebraicGeometry.SpecField.derivedPullbackMapDerivedIso j.toLRSHom.toShHom).symm

end Scheme.Modules

end AlgebraicGeometry

end
