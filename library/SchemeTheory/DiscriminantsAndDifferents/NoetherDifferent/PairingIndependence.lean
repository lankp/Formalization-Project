/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Different/NoetherDifferent/PairingIndependence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.DiscriminantsAndDifferents.NoetherDifferent.Pairing
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleComparison
public import SchemeTheory.DiscriminantsAndDifferents.TraceElement
public import Preliminaries.CommutativeAlgebra.ZariskisMainTheorem
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import SchemeTheory.DiscriminantsAndDifferents.FactorizationRefinement
public import Mathlib.RingTheory.Noetherian.Basic
public import SchemeTheory.DiscriminantsAndDifferents.TraceElement.FiniteFlat

/-!
# The Noether pairing does not depend on the factorization

The canonical pairing of the relative dualizing module with the diagonal annihilator is
constructed from a finite-open factorization. This file shows that the pairing is carried along
the canonical comparison of the dualizing modules attached to two factorizations, so that the
map it induces from the diagonal annihilator to the dual of the dualizing module is bijective
for one factorization exactly when it is for any other.

## Main results

* `DCAG.Discriminant.dualizingModule_finite`: the relative dualizing module is finite over the
  target when the base is Noetherian.
* `DCAG.Discriminant.noetherPairing_naturality` of
  `StacksFrontier.AlgebraicGeometry.Discriminant.NoetherPairingNaturality`, re-exported here, is
  the naturality of the pairing in the factorization, with no finiteness hypothesis.

## Implementation notes

Naturality is reduced to the case of `DCAG.Discriminant.selfFactorization`, the factorization
of a finite algebra through itself. There the comparison of dualizing modules has an explicit
formula on pure tensors, because the intermediate algebra of the self factorization is the
target itself and therefore dominates every other intermediate algebra. This is why the
statements here assume the target finite over the base; that is the situation in which they are
used, where the general quasi-finite case has already been localized to a finite one. Naturality
itself needs no such hypothesis and is taken from
`StacksFrontier.AlgebraicGeometry.Discriminant.NoetherPairingNaturality`, which proves it through a
common refinement of the two factorizations instead; the reduction to the self factorization
below is what
`DCAG.Discriminant.noetherPairing_naturality_selfFactorization` records.

## References

* [Stacks Project, Tag 0BVP](https://stacks.math.columbia.edu/tag/0BVP)
* [Stacks Project, Tag 0BT1](https://stacks.math.columbia.edu/tag/0BT1)
-/

@[expose] public section

open scoped TensorProduct

namespace DCAG.Discriminant

universe u v w x y

attribute [local instance] algebraDualModule

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

/-- Over a Noetherian base the relative dualizing module is a finite module over the target. -/
theorem dualizingModule_finite [IsNoetherianRing A]
    (F : FiniteOpenFactorization.{u, v, w} A B) :
    Module.Finite B (dualizingModule F) := by
  have : IsScalarTower A F.middle (Module.Dual A F.middle) := ⟨fun a c f => by
    ext x
    simpa [Algebra.smul_def, mul_assoc] using map_smul f a (c * x)⟩
  have : Module.Finite A (Module.Dual A F.middle) := inferInstance
  have : Module.Finite F.middle (Module.Dual A F.middle) :=
    Module.Finite.of_restrictScalars_finite A F.middle _
  let e : dualizingModule F ≃ₗ[B] B ⊗[F.middle] Module.Dual A F.middle :=
    (TensorProduct.comm F.middle (Module.Dual A F.middle) B).toAddEquiv.linearEquiv B
  exact Module.Finite.equiv e.symm

end DCAG.Discriminant

end
