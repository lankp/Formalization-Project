/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/HyperplaneTwistSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.AlgebraicAndFormalGeometry.ComparisonInjectivity
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyComparison.Basic
public import SchemeTheory.CohomologyOfSchemes.IdealPowerCohomologySequence
public import SchemeTheory.CohomologyOfSchemes.ProjectionFormula.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistTensorPow
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction

/-!
# Tensoring with an invertible module is exact

Let `X` be a scheme and `ℳ` an `𝒪_X`-module. Tensoring on the right by `ℳ` is an endofunctor of the
category of `𝒪_X`-modules. If `ℳ` is invertible, this functor is an equivalence of categories, so it
is exact. Twisting a short exact sequence by the powers of an invertible module therefore gives
short exact sequences. The pullback of an invertible module along a morphism of schemes is
invertible.

## Main definitions

* `DCAG.AlgebraicGeometry.HyperplaneTwistSequence.tensorRightModules`: the endofunctor `- ⊗ ℳ` of
  the category of `𝒪_X`-modules.

## Main results

* `DCAG.AlgebraicGeometry.HyperplaneTwistSequence.tensorRightModules_preservesZeroMorphisms`,
  `DCAG.AlgebraicGeometry.HyperplaneTwistSequence.tensorRightModules_preservesFiniteLimits` and
  `DCAG.AlgebraicGeometry.HyperplaneTwistSequence.tensorRightModules_preservesFiniteColimits`: the
  functor `- ⊗ ℳ` preserves zero morphisms, finite limits and finite colimits if `ℳ` is invertible.
* `DCAG.AlgebraicGeometry.HyperplaneTwistSequence.isInvertibleModule_schemeModulesPullback`: the
  pullback of an invertible module is invertible.

## References

* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open RingedSpaceModuleAdjunction
open DCAG.Ample DCAG.RelativeVeryAmple
open DCAG.Cohomology.AffineBase
open DCAG.Cohomology.FormalFunctions (cohomologyDeltaFunctor
  cohomologyDeltaFunctor_functor)
open scoped AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.HyperplaneTwistSequence

attribute [local instance] HasDerivedCategory.standard

/-! ### Tensoring on the right by an invertible module -/

/-- The endofunctor `ℱ ↦ ℱ ⊗ ℳ` of the category of `𝒪_X`-modules, for an `𝒪_X`-module `ℳ`. -/
abbrev tensorRightModules (X : Scheme.{u}) (M : X.Modules) : X.Modules ⥤ X.Modules :=
  ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
      ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
        (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X)⟩).flip.obj M)

/-- Tensoring on the right by an invertible `𝒪_X`-module preserves zero morphisms. -/
instance tensorRightModules_preservesZeroMorphisms (X : Scheme.{u}) (M : X.Modules)
    [IsInvertibleModule X M] : (tensorRightModules X M).PreservesZeroMorphisms :=
  haveI : (tensorRightModules X M).IsEquivalence :=
    DCAG.RelativeVeryAmple.isEquivalence_tensorRightFunctor_of_isInvertibleModule X M
  haveI : (tensorRightModules X M).IsLeftAdjoint :=
    ((tensorRightModules X M).asEquivalence.toAdjunction).isLeftAdjoint
  inferInstance

/-- Tensoring on the right by an invertible `𝒪_X`-module preserves finite limits. -/
instance tensorRightModules_preservesFiniteLimits (X : Scheme.{u}) (M : X.Modules)
    [IsInvertibleModule X M] : PreservesFiniteLimits (tensorRightModules X M) :=
  haveI : (tensorRightModules X M).IsEquivalence :=
    DCAG.RelativeVeryAmple.isEquivalence_tensorRightFunctor_of_isInvertibleModule X M
  haveI : (tensorRightModules X M).IsRightAdjoint :=
    ((tensorRightModules X M).asEquivalence.symm.toAdjunction).isRightAdjoint
  inferInstance

/-- Tensoring on the right by an invertible `𝒪_X`-module preserves finite colimits. -/
instance tensorRightModules_preservesFiniteColimits (X : Scheme.{u}) (M : X.Modules)
    [IsInvertibleModule X M] : PreservesFiniteColimits (tensorRightModules X M) :=
  haveI : (tensorRightModules X M).IsEquivalence :=
    DCAG.RelativeVeryAmple.isEquivalence_tensorRightFunctor_of_isInvertibleModule X M
  haveI : (tensorRightModules X M).IsLeftAdjoint :=
    ((tensorRightModules X M).asEquivalence.toAdjunction).isLeftAdjoint
  inferInstance

/-- The pullback of an invertible `𝒪_S`-module along a morphism of schemes `X ⟶ S` is an invertible
`𝒪_X`-module ([Stacks, Tag 0B8L]). -/
instance isInvertibleModule_schemeModulesPullback {X S : Scheme.{u}} (f : X ⟶ S) (M : S.Modules)
    [IsInvertibleModule S M] : IsInvertibleModule X ((Scheme.Modules.pullback f).obj M) :=
  DCAG.InvertiblePullback.isInvertibleModule_pullback f M

end DCAG.AlgebraicGeometry.HyperplaneTwistSequence
