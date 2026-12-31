/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedModuleEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedZariskiTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedZariskiDerivedEquivalence
public import Preliminaries.Categories.Functor.FlipObjOfUncurryIso
public import Preliminaries.CohomologyOnSites.DerivedTensor.ModelComparison
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons

/-!
# The derived tensor product of a scheme and of the algebraic space it represents

Let `T` be a scheme of the big fppf site, `h_T` the algebraic space it represents, and
`ε^* : D(𝒪_T) ⥤ D(𝒪_{h_T})` the derived associated-module functor from the Zariski site of `T` to
the small étale site of `h_T`. It commutes with the derived tensor products of the two sites, by
[Stacks, Tag 07A4] for the morphism of ringed topoi `ε`.

## Main definitions

* `AlgebraicGeometry.Space.representedZariskiDerivedPullbackIsoAssociatedModule`: the derived
  pullback `Lε^*` is the functor induced by the exact associated-module functor.
* `AlgebraicGeometry.Space.representedZariskiDerivedPullbackTensorProductIso`:
  `Lε^*(E ⊗^L K) ≅ Lε^*E ⊗^L Lε^*K`, naturally in both variables.
* `AlgebraicGeometry.Space.representedDerivedAssociatedModuleTensorIso`:
  `ε^*(E ⊗^L K) ≅ ε^*E ⊗^L ε^*K` for fixed `K`, naturally in `E`.

## References

* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
* [Stacks Project, Tag 071Q](https://stacks.math.columbia.edu/tag/071Q)
-/

@[expose] public noncomputable section

open CategoryTheory DCAG.DerivedTensor.RingedSite

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 5000] SmallEtale.instHasSheafify
  SmallEtale.instWEqualsLocallyBijective

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (T : BigFppfOver B S hS)

/-- The derived pullback `Lε^*` of the morphism of ringed topoi `ε` from the small étale site of
`h_T` to the Zariski site of `T` is the functor on derived categories induced by the exact
associated-module functor `ε^*`. -/
def representedZariskiDerivedPullbackIsoAssociatedModule :
    representedZariskiDerivedPullback B S hS T ≅ representedDerivedAssociatedModule B S hS T :=
  let hT := isAlgebraicSpace_yoneda B S hS T
  representedZariskiDerivedPullbackIso B S hS T ≪≫
    @DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _ _ _ _ _ _ _
      (representedZariskiModulePullback B S hS T) _ _ _ _
      (additive_representedAssociatedModule B S hS T hT)
      (preservesFiniteLimits_representedAssociatedModule B S hS T hT)
      (preservesFiniteColimits_representedAssociatedModule B S hS T hT)
      (representedZariskiModulePullbackAssociatedModuleIso
        B S hS T)

/-- **The derived pullback `Lε^*` commutes with derived tensor products**:
`Lε^*(E ⊗^L K) ≅ Lε^*E ⊗^L Lε^*K` for `E, K ∈ D(𝒪_T)`, as an isomorphism of functors on
`D(𝒪_T) × D(𝒪_T)`, for the derived tensor product of the ringed space `T`. It is
`representedZariskiDerivedPullbackTensorIso` ([Stacks, Tag 07A4]) after the comparison of the two
derived tensor products on the Zariski site. -/
def representedZariskiDerivedPullbackTensorProductIso :
    Functor.uncurry.obj (derivedTensorProductFunctor
        (representedScheme B S hS T).toRingedSpace.sheaf) ⋙
        representedZariskiDerivedPullback B S hS T ≅
      (representedZariskiDerivedPullback B S hS T).prod
          (representedZariskiDerivedPullback B S hS T) ⋙
        Functor.uncurry.obj (smallEtaleDerivedTensor B S hS (representedSpace T)) :=
  Functor.isoWhiskerRight (Functor.uncurry.mapIso (derivedTensorProductFunctorIsoSheafOfModules.{u}
    (representedScheme B S hS T).zariskiRingedSite)) _ ≪≫
  representedZariskiDerivedPullbackTensorIso T

/-- **`ε^*(E ⊗^L K) ≅ ε^*E ⊗^L ε^*K`**, naturally in `E ∈ D(𝒪_T)`, for a fixed `K ∈ D(𝒪_T)`: the
derived tensor product on the Zariski site of `T` corresponds to the one on the small étale site of
`h_T`. -/
def representedDerivedAssociatedModuleTensorIso
    (K : DerivedCategory ((BigFppfOver.toScheme B S hS).obj T).Modules) :
    (derivedTensorProductFunctor
        ((BigFppfOver.toScheme B S hS).obj T).toRingedSpace.sheaf).flip.obj K ⋙
        representedDerivedAssociatedModule B S hS T ≅
      representedDerivedAssociatedModule B S hS T ⋙
        (smallEtaleDerivedTensor B S hS (representedSpace T)).flip.obj
          ((representedDerivedAssociatedModule B S hS T).obj K) :=
  let e := representedZariskiDerivedPullbackIsoAssociatedModule T
  Functor.isoWhiskerLeft _ e.symm ≪≫
    Functor.flipObjIsoOfUncurryIso (representedZariskiDerivedPullbackTensorProductIso T) K ≪≫
    Functor.isoWhiskerRight e _ ≪≫
    Functor.isoWhiskerLeft _
      ((smallEtaleDerivedTensor B S hS (representedSpace T)).flip.mapIso (e.app K))

end AlgebraicGeometry.Space
