/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RestrictionOfPerfectObjects.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeAffineTransport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeBridge
public import Preliminaries.CohomologyOfSheaves.AffineCrossing
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExactAlongAnIsomorphism
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
public import Preliminaries.CohomologyOfSheaves.DerivedPullbackAlongOpenImmersion
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.BasicProperties
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DirectSummands
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Pushforward
public import Preliminaries.CohomologyOfSheaves.RestrictTarget
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeConverse
public import Preliminaries.SheavesOnSpaces.Conormal.RestrictPullback
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.KoszulPushforward
public import SchemeTheory.PropertiesOfSchemes.Extend.GraphKernel
import Preliminaries.Tags.StacksAttribute

/-!
# Restrictions of perfect objects are perfect

The derived pullback of a perfect object is perfect ([Stacks, Tag 09UA]). In particular its
restriction to an open subspace of a ringed space, to an open subscheme and along an isomorphism of
schemes is perfect.

## Main results

* `AlgebraicGeometry.RingedSpace.isPerfect_derivedRestrictModules`: the derived restriction of a
  perfect object to an open subspace is perfect.
* `AlgebraicGeometry.Scheme.Modules.isPerfect_restrictFunctor_mapDerivedCategory`: the same for
  an open subscheme `U` of a scheme, in the `restrictFunctor U.ι` spelling.
* `AlgebraicGeometry.Scheme.Modules.isPerfect_restrictFunctor_mapDerivedCategory_of_isIso`:
  perfectness transports along restriction to an isomorphic scheme.

## References

* [Stacks, Tag 09UA](https://stacks.math.columbia.edu/tag/09UA)
* [Stacks, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.RingedSpace

/-- The derived restriction of a perfect object to an open subspace is perfect. The perfect-object
companion of `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.isPseudoCoherent_derivedPullback`:
restriction to `W` is the derived pullback along the inclusion of `W`, and the derived pullback of a
perfect object is perfect by
`AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.isPerfect_derivedPullback`. -/
public theorem isPerfect_derivedRestrictModules (X : RingedSpace.{u, u}) (W : Opens X.carrier)
    (E : DerivedCategory (OXMod.{u, u} X)) (hE : IsPerfect (X := X) E) :
    IsPerfect (X := X.restrict W.isOpenEmbedding) ((derivedRestrictModules X W).obj E) :=
  IsPerfect.of_iso (X := X.restrict W.isOpenEmbedding)
    (KFlatDerivedPullback.isPerfect_derivedPullback (X.ofRestrict W.isOpenEmbedding) E hE)
    ((DCAG.Cohomology.DerivedOpenImmersion.derivedPullbackModuleRestrictionIso X W).app E)

end AlgebraicGeometry.RingedSpace

namespace AlgebraicGeometry.Scheme.Modules

/-- The restriction of a perfect object to an open subscheme is perfect. -/
public theorem isPerfect_restrictFunctor_mapDerivedCategory (Z : Scheme.{u}) (U : Z.Opens)
    (E : DerivedCategory (OXMod.{u, u} Z.toRingedSpace))
    (hE : RingedSpace.IsPerfect (X := Z.toRingedSpace) E) :
    RingedSpace.IsPerfect (X := U.toScheme.toRingedSpace)
      ((restrictFunctor U.ι).mapDerivedCategory.obj E) :=
  (RingedSpace.isPerfect_derivedRestrictModules Z.toRingedSpace U E hE).of_iso
    ((RingedSpace.derivedRestrictModulesIsoRestrictFunctor Z U).app E)

/-- The restriction of a perfect object along an isomorphism of schemes is perfect. -/
public theorem isPerfect_restrictFunctor_mapDerivedCategory_of_isIso {A B : Scheme.{u}}
    (g : A ⟶ B) [IsIso g] (E : DerivedCategory (OXMod.{u, u} B.toRingedSpace))
    (hE : RingedSpace.IsPerfect (X := B.toRingedSpace) E) :
    RingedSpace.IsPerfect (X := A.toRingedSpace)
      ((restrictFunctor g).mapDerivedCategory.obj E) :=
  RingedSpace.IsPerfect.of_iso (X := A.toRingedSpace)
    (RingedSpace.KFlatDerivedPullback.isPerfect_derivedPullback g.toLRSHom.toShHom E hE)
    ((derivedRestrictIsoDerivedPullback g).app E).symm

end AlgebraicGeometry.Scheme.Modules
