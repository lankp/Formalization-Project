/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.AlgebraicGeometry.CoherentTFAE.Basic
public import StacksFrontier.AlgebraicGeometry.Duality.ExtensionZeroCoherent.DeligneSystemHom

/-!
# Bounded complexes with coherent cohomology on a scheme

A bounded complex with coherent cohomology on a scheme has quasi-coherent cohomology.

## Main results

* `AlgebraicGeometry.boundedCoherentDerived_le_isQuasicoherent`: `D^b_coh(Y) ⊆ D_qc(Y)` for a
  scheme `Y`.

## References

* [Stacks Project, Tag 01BW](https://stacks.math.columbia.edu/tag/01BW)
-/

public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

/-- `D^b_coh(Y) ⊆ D_qc(Y)` for a scheme `Y`: a coherent module is quasi-coherent
([Stacks, Tag 01BW], AxiomMath's
`Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent`). -/
theorem boundedCoherentDerived_le_isQuasicoherent (Y : Scheme.{u}) :
    boundedCoherentDerived Y ≤ DerivedCategoryB.derivedCategoryB (A := Y.Modules)
      (SheafOfModules.isQuasicoherent Y.ringCatSheaf) := fun E hE n ↦
  have : ((DerivedCategory.homologyFunctor Y.Modules n).obj E).IsCoherent := hE.2 n
  (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).1

end AlgebraicGeometry
