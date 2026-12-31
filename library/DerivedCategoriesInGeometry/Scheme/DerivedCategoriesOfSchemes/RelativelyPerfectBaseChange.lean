/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativelyPerfectBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeAffineTransport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeBridge
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectObject
public import Preliminaries.CohomologyOfSheaves.AffineCrossing
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.RestrictionToAnOpen
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionAssociativity
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfQuasiIsomorphisms
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.CanonicalTruncation
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DirectSummands
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Pushforward
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.PullbackOnRingedSpaces
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedTensorStalk
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Triangles
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.CommutativeAlgebra.Coherent.Basic
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.Coproducts
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation
public import Preliminaries.DerivedCategories.StrictlyPerfectRestrictionOfLE
public import Preliminaries.DifferentialGradedAlgebra.Module.BalancedTensorProduct
public import Preliminaries.ModulesOnSites.Sheaf.FlatOpenRestriction
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkAdditive
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChangeTorAmplitude
public import Preliminaries.MoreOnAlgebra.Perfect.Defs
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeConverse
public import Preliminaries.MoreOnAlgebra.TensorComplex.BifunctorSingleRightComplex
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.Tor.Flat
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModuleFunctors
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.KoszulPushforward
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde

/-!
# Base change of relative perfectness

Let `f : X ⟶ S` be flat and locally of finite presentation, `g : S' ⟶ S` arbitrary and
`g' : S' ×_S X ⟶ X` the projection. By [Stacks, Tag 0DI5] the derived pullback along `g'` of an
`S`-perfect object is `S'`-perfect. This file proves the lemmas on Tor amplitude for it: Tor
amplitude of an object of `D(𝒪)` is that of its stalks ([Stacks, Tag 09U9]), and over a ring it does
not depend on the universe of the modules.

## Main results

* `DCAG.TorAmplitude.hasTorAmplitudeIn_canonicalDerivedTensorProduct_iff`: Tor amplitude
  at the canonical derived tensor product of [Stacks, Tag 0BYI], read through
  `CategoryTheory.DerivedCategory.HasTorAmplitudeIn`, is
  `DCAG.TorAmplitude.HasTorAmplitudeCanonical`.
* `DCAG.TorAmplitude.hasTorAmplitudeCanonical_iff_lift`: Tor amplitude over a ring is
  unchanged by lifting the module universe.
* `DCAG.SheafOfModules.DerivedTensorStalk.hasTorAmplitudeCanonical_forall_stalk_iff`:
  [Stacks, Tag 09U9] in the ring-level
  vocabulary — Tor amplitude of an object of `D(𝒪)` for the derived tensor product of
  [Stacks, Tag 06YU] is the canonical Tor amplitude of each of its stalks over the stalk ring.

## References

* [Stacks, Tag 0DI5](https://stacks.math.columbia.edu/tag/0DI5)
* [Stacks, Tag 0DI0](https://stacks.math.columbia.edu/tag/0DI0)
* [Stacks, Tag 0C0V](https://stacks.math.columbia.edu/tag/0C0V)
* [Stacks, Tag 09U7](https://stacks.math.columbia.edu/tag/09U7)
* [Stacks, Tag 09U9](https://stacks.math.columbia.edu/tag/09U9)
* [Stacks, Tag 08CB](https://stacks.math.columbia.edu/tag/08CB)
* [Stacks, Tag 08CC](https://stacks.math.columbia.edu/tag/08CC)
* [Stacks, Tag 08CG](https://stacks.math.columbia.edu/tag/08CG)
* [Stacks, Tag 0654](https://stacks.math.columbia.edu/tag/0654)
* [Stacks, Tag 0BYI](https://stacks.math.columbia.edu/tag/0BYI)
* [Stacks, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

universe u

attribute [local instance] HasDerivedCategory.standard

/-! ### Tor amplitude at the canonical derived tensor product of a ring -/

namespace DCAG.TorAmplitude

/-- Tor amplitude at the canonical derived tensor product, in the two vocabularies. The
predicate `CategoryTheory.DerivedCategory.HasTorAmplitudeIn` applied to the derived tensor
product of [Stacks, Tag 0BYI] is `DCAG.TorAmplitude.HasTorAmplitudeCanonical`. -/
public theorem hasTorAmplitudeIn_canonicalDerivedTensorProduct_iff (R : Type u) [CommRing R]
    (K : DerivedCategory (ModuleCat.{u} R)) (a b : ℤ) :
    CategoryTheory.DerivedCategory.HasTorAmplitudeIn
        (CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R).tensor K a b ↔
      HasTorAmplitudeCanonical R K a b := by
  rw [hasTorAmplitudeCanonical_iff_hasFlatRepresentative]
  exact hasTorAmplitude_iff_hasFlatRepresentative (canonicalTensorComparison R)
    (canonicalTensorIsLeftDerived R) K a b

/-- Tor amplitude over a ring is unchanged by lifting the module universe. An object of
`D(R)` has canonical Tor amplitude in `[a, b]` exactly when its image in the module category one
universe up does. -/
public theorem hasTorAmplitudeCanonical_iff_lift (R : Type u) [CommRing R]
    (E : DerivedCategory (ModuleCat.{u} R)) (a b : ℤ) :
    HasTorAmplitudeCanonical R E a b ↔ HasTorAmplitudeCanonicalLift.{u, u, u} E a b := by
  refine ⟨AlgebraicGeometry.BaseChangeTorAmplitude.hasTorAmplitudeCanonical_moduleLift E a b,
    fun h ↦ ?_⟩
  have e := DerivedCategory.Q.objObjPreimageIso E
  have h' : HasTorAmplitudeCanonicalLift.{u, u, u}
      (DerivedCategory.Q.obj (DerivedCategory.Q.objPreimage E)) a b :=
    AlgebraicGeometry.BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso
      ((moduleLift.{u, u, u} R).mapDerivedCategory.mapIso e.symm) a b h
  exact AlgebraicGeometry.BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso e a b
    (AlgebraicGeometry.BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_moduleLift _ a b h')

end DCAG.TorAmplitude

/-! ### [Stacks, Tag 09U9] in the ring-level vocabulary -/

namespace DCAG.SheafOfModules.DerivedTensorStalk

open DCAG.TorAmplitude

variable {X : TopCat.{u}}
  (R : CategoryTheory.Sheaf.{u, u, u, u + 1} (Opens.grothendieckTopology X) CommRingCat.{u})

/-- [Stacks, Tag 09U9] in the ring-level vocabulary. An object of `D(𝒪)` has Tor amplitude in
`[a, b]` for the derived tensor product of [Stacks, Tag 06YU] exactly when each of its stalks has
canonical Tor amplitude in `[a, b]` over the stalk ring. -/
public theorem hasTorAmplitudeCanonical_forall_stalk_iff
    (E : DerivedCategory (DCAG.DerivedTensor.RingedSite.Modules R)) (a b : ℤ) :
    letI : (Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
      inferInstance
    letI := fun (y : X) ↦ AlgebraicGeometry.SheafOfModules.stalkFunctor_additive
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) y
    letI := fun (y : X) ↦ AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesFiniteLimits
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) y
    letI := fun (y : X) ↦ AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesColimits
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) y
    CategoryTheory.DerivedCategory.HasTorAmplitudeIn
        (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct R).tensor E a b ↔
      ∀ y : X, HasTorAmplitudeCanonical
        (TopCat.Presheaf.stalk (C := RingCat.{u})
          (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R).obj y)
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor
          (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) y).mapDerivedCategory.obj E)
        a b := by
  let : (Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    inferInstance
  let := fun (y : X) ↦ AlgebraicGeometry.SheafOfModules.stalkFunctor_additive
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) y
  let := fun (y : X) ↦ AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesFiniteLimits
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) y
  let := fun (y : X) ↦ AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesColimits
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) y
  rw [hasTorAmplitudeIn_canonical_iff_forall_stalk R E a b]
  exact forall_congr' fun y ↦ hasTorAmplitudeIn_canonicalDerivedTensorProduct_iff _ _ a b

end DCAG.SheafOfModules.DerivedTensorStalk
