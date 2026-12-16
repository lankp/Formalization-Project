/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Supported.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.MayerVietoris
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleModuleExtensionByZero
import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedEtalePullback
import StacksFrontier.AlgebraicGeometry.Spaces.DerivedSupportEtaleRestriction
import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.SquareLocality
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.PushforwardOfSupportedPerfect
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedOnComplement
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.InductionPrinciple.QcqsInduction
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiCompactSupport
import StacksFrontier.AlgebraicGeometry.Spaces.SpectralPoints
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiCompactQuasiSeparatedOverAffine
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.QuasiCompact
import StacksFrontier.AlgebraicGeometry.Spaces.Affine
import StacksFrontier.AlgebraicGeometry.Spaces.ElementaryDistinguishedSquareSubmodules
import StacksFrontier.AlgebraicGeometry.Duality.KoszulTruncatedOrthogonality
import StacksFrontier.AlgebraicGeometry.Duality.KoszulOrthogonality.Abstract
import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.GlobalSectionLinear
import StacksFrontier.RingTheory.Dualizing.MapDerivedCategory
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedModulePullbackEtale
import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.KoszulDetection
import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.UnitLocus
import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.GenerationStep
import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.AffineLift
import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.SquareQcqs
import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.ExcisionDerived
import StacksFrontier.AlgebraicGeometry.Spaces.DerivedPushforwardEtaleBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedDirectImage
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.PerfectRetract
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.ApproximationSquareGeometry
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedPerfectGenerator
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.ApproximationExtensionByZero
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.PerfectSupportedExtension
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedLiftTransport

/-!
# Global functions for Koszul objects on an algebraic space

AxiomMath's Koszul objects (`AlgebraicGeometry.Space.koszul`, with `VanishesWhereUnit`,
`unitLocusSieve` and their properties, `Spaces/CompactGeneration/KoszulDetection.lean`,
`UnitLocus.lean` and `GenerationStep.lean`) are indexed by lists of global functions, which
AxiomMath writes with the local notation `globalRing hX`.  This file names that ring and
gathers the AxiomMath modules used by `FourierMukai/AlgebraicSpace/Supported/Detecting.lean`,
which proves the supported form of Stacks 0GFI ((7) ⇒ (1)) on `D_{QCoh,T}(𝒪_X)` (GL26
Lemma A.9, `lem:preferred_eq_class`, preferred-class clause) by the induction of AxiomMath's
proof of 0GFI over elementary distinguished squares (Stacks 08GP).

## Main definitions

* `globalRingSp hX`: the ring of global functions on `X`, AxiomMath's `globalRing hX`.

## Main results

* `modules_eq_ringedToposModules`: the category of `𝒪_X`-modules in AxiomMath's two spellings
  is the same.

## Implementation notes

The instance context is that of AxiomMath's `Spaces/Perfect/DetectingBoundedBelow.lean` and
`Spaces/Perfect/PerfectSupportedExtension.lean` (`SheafOfModules.instAbelian` at priority 5000,
`HasDerivedCategory.standard`, the sheafification instances of the small étale site).

## References

* [GL26, Lemma A.9] (`lem:preferred_eq_class`).
* Stacks Project, Tags 08GP, 09IR, 0GFI.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open AlgebraicGeometry AlgebraicGeometry.Space
open Stacks.Cohomology.DerivedPushforward (derivedPushforward)

namespace RelativeFM.Spaces.Supported

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance] HasDerivedCategory.standard
  AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] smallEtaleRingedSite_hasSheafify_addCommGrpCat
  smallEtaleRingedSite_wEqualsLocallyBijective_addCommGrpCat

attribute [local instance] pointTopology

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

section Koszul

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The ring of global functions on `X` (AxiomMath's local notation `globalRing hX`). -/
abbrev globalRingSp (hX : IsAlgebraicSpace B S hS X) :=
  Stacks.Cohomology.SiteModules.GlobalSectionRing
    (Stacks.SheafOfModules.Tensor.ringSheaf
      (AlgebraicGeometry.RingedSite.O (smallEtaleRingedSite _ _ _ _ hX)))

end Koszul

/-- The category of `𝒪_X`-modules in AxiomMath's two spellings is the same (`rfl`). -/
theorem modules_eq_ringedToposModules {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    (X : AlgebraicSpaces B S hS) :
    SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X) =
      Space.Modules.{u, u} B S hS X.1 X.2 := rfl

end RelativeFM.Spaces.Supported
