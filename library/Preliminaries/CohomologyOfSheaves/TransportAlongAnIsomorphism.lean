/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/TransportAlongAnIsomorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.AlongAnIsomorphism
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatOpcycles
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback

/-!
# Tor amplitude and perfectness along an isomorphism of ringed spaces

Let `e : X ≅ Y` be an isomorphism of ringed spaces and `E` an object of `D(𝒪_Y)`. Then `E` has
Tor amplitude in `[a, b]` if and only if `Le.hom^* E` does, and `E` is perfect if and only if
`Le.hom^* E` is.

## Main results

* `DCAG.Cohomology.TransportAlongIso.hasTorAmplitude_derivedPullback_iff`
* `DCAG.Cohomology.TransportAlongIso.isPerfect_derivedPullback_iff`

## Implementation notes

Both directions are the one-directional statements for an arbitrary morphism of ringed spaces --
`DCAG.Cohomology.TorAmplitude.Pullback.hasTorAmplitude_derivedPullback` and
`AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.isPerfect_derivedPullback` -- applied once
along `e.hom` and once along `e.inv`; the round trip is undone by
`DCAG.Cohomology.DerivedPullbackAlongIso.derivedPullbackHomInvIso`, and both predicates depend
only on the isomorphism class of their argument.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open StrictlyPerfect RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open DCAG.Cohomology.DerivedPullbackAlongIso (derivedPullbackHomInvIso)

namespace DCAG.Cohomology.TransportAlongIso

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X Y : RingedSpace.{u, u}} (e : X ≅ Y)

/-- **Tor amplitude transports along an isomorphism of ringed spaces.** An object of `D(𝒪_Y)`
has Tor amplitude in `[a, b]` exactly when its derived pullback along `e` does. -/
theorem hasTorAmplitude_derivedPullback_iff (E : DerivedCategory (OXMod.{u} Y)) (a b : ℤ) :
    DCAG.Cohomology.TorAmplitude.HasTorAmplitude X ((derivedPullback e.hom).obj E) a b ↔
      DCAG.Cohomology.TorAmplitude.HasTorAmplitude Y E a b := by
  refine ⟨fun h => ?_, DCAG.Cohomology.TorAmplitude.Pullback.hasTorAmplitude_derivedPullback
    e.hom E a b⟩
  exact DCAG.Cohomology.TorAmplitude.FlatOpcycles.hasTorAmplitude_of_iso.{u, u + 1}
    (DCAG.Cohomology.TorAmplitude.Pullback.hasTorAmplitude_derivedPullback e.inv
      ((derivedPullback e.hom).obj E) a b h)
    ((derivedPullbackHomInvIso e).app E).symm

/-- **Perfectness transports along an isomorphism of ringed spaces.** An object of `D(𝒪_Y)` is
perfect exactly when its derived pullback along `e` is. -/
theorem isPerfect_derivedPullback_iff (E : DerivedCategory (OXMod.{u, u} Y)) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X) ((derivedPullback e.hom).obj E) ↔
      DCAG.Cohomology.PerfectComplexes.IsPerfect (X := Y) E := by
  refine ⟨fun h => ?_, AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.isPerfect_derivedPullback
    e.hom E⟩
  exact DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso.{u, u + 1}
    ((derivedPullbackHomInvIso e).app E)
    (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.isPerfect_derivedPullback e.inv
      ((derivedPullback e.hom).obj E) h)

/-! ### The scheme-level statements -/

/-- An isomorphism of schemes is an isomorphism of the underlying ringed spaces. -/
def ringedSpaceIsoOfSchemeIso {X Y : Scheme.{u}} (e : X ≅ Y) :
    X.toLocallyRingedSpace.toRingedSpace ≅ Y.toLocallyRingedSpace.toRingedSpace :=
  (Scheme.forgetToLocallyRingedSpace ⋙ LocallyRingedSpace.forgetToSheafedSpace).mapIso e

/-- **Tor amplitude transports along an isomorphism of schemes.** -/
theorem hasTorAmplitude_derivedPullback_scheme_iff {X Y : Scheme.{u}} (e : X ≅ Y)
    (E : DerivedCategory (OXMod.{u} Y.toLocallyRingedSpace.toRingedSpace)) (a b : ℤ) :
    DCAG.Cohomology.TorAmplitude.HasTorAmplitude X.toLocallyRingedSpace.toRingedSpace
        ((derivedPullback (ringedSpaceIsoOfSchemeIso e).hom).obj E) a b ↔
      DCAG.Cohomology.TorAmplitude.HasTorAmplitude Y.toLocallyRingedSpace.toRingedSpace E a b :=
  hasTorAmplitude_derivedPullback_iff (ringedSpaceIsoOfSchemeIso e) E a b

/-- **Perfectness transports along an isomorphism of schemes.** -/
theorem isPerfect_derivedPullback_scheme_iff {X Y : Scheme.{u}} (e : X ≅ Y)
    (E : DerivedCategory (OXMod.{u, u} Y.toLocallyRingedSpace.toRingedSpace)) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect
        (X := X.toLocallyRingedSpace.toRingedSpace)
        ((derivedPullback (ringedSpaceIsoOfSchemeIso e).hom).obj E) ↔
      DCAG.Cohomology.PerfectComplexes.IsPerfect
        (X := Y.toLocallyRingedSpace.toRingedSpace) E :=
  isPerfect_derivedPullback_iff (ringedSpaceIsoOfSchemeIso e) E

end DCAG.Cohomology.TransportAlongIso

end
