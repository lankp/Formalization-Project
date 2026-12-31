/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/DerivedPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Preliminaries.SheavesOfModules.TensorExactness
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionUnconditional
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.OnARingedSpace
import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.DerivedPullbackOfKFlat
import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
import Preliminaries.SheavesOfModules.TensorAndDuals.FlatPullback
import Preliminaries.Tags.StacksAttribute

/-!
# Tor amplitude and derived pullback

## Main results

* `DCAG.Cohomology.TorAmplitude.Pullback.hasTorAmplitude_derivedPullback`: the derived pullback
  along a morphism of ringed spaces preserves Tor amplitude in `[a, b]`.

## References

* [The Stacks Project, Tag 09U8](https://stacks.math.columbia.edu/tag/09U8)
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open StrictlyPerfect RingedSpaceModuleAdjunction
open AlgebraicGeometry.RingedSpace.KFlatDerivedPullback
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

namespace DCAG.Cohomology.TorAmplitude.Pullback

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The derived pullback of an object of Tor amplitude in `[a, b]` along a morphism of ringed spaces
has Tor amplitude in `[a, b]`. -/
@[stacks 09U8]
theorem hasTorAmplitude_derivedPullback (E : DerivedCategory (OXMod.{u, u} Y)) (a b : ℤ)
    (hE : HasTorAmplitude Y E a b) : HasTorAmplitude X ((derivedPullback f).obj E) a b := by
  obtain ⟨K, hflat, hzero, ⟨e⟩⟩ := (hasTorAmplitude_iff_exists_flat_representative E a b).1 hE
  have hK : K.IsStrictlyLE b := (CochainComplex.isStrictlyLE_iff K b).2
    fun i hi ↦ hzero i fun h ↦ absurd h.2 (not_le.2 hi)
  have iso : DerivedCategory.Q.obj
      (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≅
        (derivedPullback f).obj E :=
    ((derivedPullback f).mapIso e.symm ≪≫ derivedPullbackIsoPullbackOfKFlat f K
      (kFlat_of_boundedAbove_of_flat Y K ⟨b, hK⟩ hflat)).symm
  exact hasTorAmplitude_of_flat_representative (X := X) ((derivedPullback f).obj E) a b
    (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    (fun i ↦ DCAG.SheafOfModules.modulePullback_isFlat f (K.X i) (hflat i))
    (fun i hi ↦ (modulePullback f).map_isZero (hzero i hi))
    iso

end DCAG.Cohomology.TorAmplitude.Pullback

end
