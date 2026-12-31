/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/TransportAlongAnIsomorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionUnconditional
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.OnARingedSpace
import Preliminaries.CohomologyOfSheaves.DerivedPullback.AlongAnIsomorphism
import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedPullback

/-!
# Tor amplitude and perfect complexes along an isomorphism of ringed spaces

Let $e \colon X \cong Y$ be an isomorphism of ringed spaces and $E$ an object of $D(\mathcal O_Y)$.
Then $E$ has Tor amplitude in $[a, b]$ if and only if $Le^*E$ has, and $E$ is perfect if and only if
$Le^*E$ is.

## Main results

* `DCAG.Cohomology.TransportAlongIso.hasTorAmplitude_derivedPullback_iff` and
  `DCAG.Cohomology.TransportAlongIso.isPerfect_derivedPullback_iff`: the two statements.
* `DCAG.Cohomology.TransportAlongIso.hasTorAmplitude_derivedPullback_scheme_iff` and
  `DCAG.Cohomology.TransportAlongIso.isPerfect_derivedPullback_scheme_iff`: the same for an
  isomorphism of schemes. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open StrictlyPerfect RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open DCAG.Cohomology.DerivedPullbackAlongIso (derivedPullbackHomInvIso)

namespace DCAG.Cohomology.TransportAlongIso

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X Y : RingedSpace.{u, u}} (e : X ≅ Y)

/-- An object $E$ of $D(\mathcal O_Y)$ has Tor amplitude in $[a, b]$ if and only if $Le^*E$ has, for
an isomorphism $e \colon X \cong Y$ of ringed spaces. -/
theorem hasTorAmplitude_derivedPullback_iff (E : DerivedCategory (OXMod.{u} Y)) (a b : ℤ) :
    DCAG.Cohomology.TorAmplitude.HasTorAmplitude X ((derivedPullback e.hom).obj E) a b ↔
      DCAG.Cohomology.TorAmplitude.HasTorAmplitude Y E a b := by
  refine ⟨fun h ↦ ?_, DCAG.Cohomology.TorAmplitude.Pullback.hasTorAmplitude_derivedPullback
    e.hom E a b⟩
  exact DCAG.Cohomology.TorAmplitude.HasTorAmplitude.of_iso.{u, u + 1}
    (DCAG.Cohomology.TorAmplitude.Pullback.hasTorAmplitude_derivedPullback e.inv
      ((derivedPullback e.hom).obj E) a b h)
    ((derivedPullbackHomInvIso e).app E).symm

/-- An object $E$ of $D(\mathcal O_Y)$ is perfect if and only if $Le^*E$ is, for an isomorphism
$e \colon X \cong Y$ of ringed spaces. -/
theorem isPerfect_derivedPullback_iff (E : DerivedCategory (OXMod.{u, u} Y)) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X) ((derivedPullback e.hom).obj E) ↔
      DCAG.Cohomology.PerfectComplexes.IsPerfect (X := Y) E := by
  refine ⟨fun h ↦ ?_, AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.isPerfect_derivedPullback
    e.hom E⟩
  exact DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso.{u, u + 1}
    ((derivedPullbackHomInvIso e).app E)
    (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.isPerfect_derivedPullback e.inv
      ((derivedPullback e.hom).obj E) h)

/-! ### The scheme-level statements -/

/-- The isomorphism of ringed spaces underlying an isomorphism of schemes. -/
def ringedSpaceIsoOfSchemeIso {X Y : Scheme.{u}} (e : X ≅ Y) :
    X.toLocallyRingedSpace.toRingedSpace ≅ Y.toLocallyRingedSpace.toRingedSpace :=
  (Scheme.forgetToLocallyRingedSpace ⋙ LocallyRingedSpace.forgetToSheafedSpace).mapIso e

/-- An object $E$ of $D(\mathcal O_Y)$ has Tor amplitude in $[a, b]$ if and only if $Le^*E$ has, for
an isomorphism $e \colon X \cong Y$ of schemes. -/
theorem hasTorAmplitude_derivedPullback_scheme_iff {X Y : Scheme.{u}} (e : X ≅ Y)
    (E : DerivedCategory (OXMod.{u} Y.toLocallyRingedSpace.toRingedSpace)) (a b : ℤ) :
    DCAG.Cohomology.TorAmplitude.HasTorAmplitude X.toLocallyRingedSpace.toRingedSpace
        ((derivedPullback (ringedSpaceIsoOfSchemeIso e).hom).obj E) a b ↔
      DCAG.Cohomology.TorAmplitude.HasTorAmplitude Y.toLocallyRingedSpace.toRingedSpace E a b :=
  hasTorAmplitude_derivedPullback_iff (ringedSpaceIsoOfSchemeIso e) E a b

/-- An object $E$ of $D(\mathcal O_Y)$ is perfect if and only if $Le^*E$ is, for an isomorphism
$e \colon X \cong Y$ of schemes. -/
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
