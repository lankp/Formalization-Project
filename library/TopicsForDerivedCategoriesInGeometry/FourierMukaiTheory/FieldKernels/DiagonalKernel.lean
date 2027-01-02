/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.DiagonalKernelIdentity
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.InverseKernels

/-!
# The diagonal is the kernel of an equivalence

For a separated Noetherian scheme $Y$ over $S$, the integral transform whose kernel is the structure
sheaf of the diagonal is the identity.  In particular every such scheme is a Fourier–Mukai partner
of itself.

## Main results

* `DCAG.FieldKernels.isPartnerKernel_diagonal`
-/

@[expose] public section

open AlgebraicGeometry.Scheme.Modules (derivedPushforward)
open AlgebraicGeometry CategoryTheory Limits
open DCAG.Duality hiding derivedPushforward
open DCAG.CategoricalPreliminaries DCAG.IntegralTransform
open DCAG.CompleteIntersection

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.FieldKernels

variable {S Y : Scheme.{u}} (f : Y ⟶ S) [IsSeparated f]

/-- **The structure sheaf of the diagonal is the kernel of an equivalence.** -/
theorem isPartnerKernel_diagonal [AlgebraicGeometry.IsNoetherian Y]
    [AlgebraicGeometry.IsNoetherian (pullback f f)] :
    IsPartnerKernel f f ((derivedPushforward (pullback.diagonal f)).obj (derivedUnitObject Y)) := by
  let e := fourierMukaiDiagonalKernelIso f
  have hE := mem_boundedCoherentDerived_derivedPushforward (pullback.diagonal f)
    (derivedUnitObject Y) (boundedCoherentDerived_single inferInstance)
  have hQ (M : DerivedCategory Y.Modules) (hM : derivedQuasiCoherent Y M) :
      derivedQuasiCoherent Y ((fourierMukai f f
        ((derivedPushforward (pullback.diagonal f)).obj (derivedUnitObject Y))).obj M) :=
    (derivedQuasiCoherent Y).prop_of_iso (e.symm.app M) hM
  refine ⟨hE, hQ, Functor.isEquivalence_of_iso (F := 𝟭 _) ?_⟩
  exact ((derivedQuasiCoherent Y).fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (derivedQuasiCoherent Y).ι e).symm

end DCAG.FieldKernels
