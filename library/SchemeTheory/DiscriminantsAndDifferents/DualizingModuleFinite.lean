/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Different/NoetherDifferent/PairingIndependence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.DiscriminantsAndDifferents.DualizingModule

/-!
# The relative dualizing module is finite

## Main results

* `DCAG.Discriminant.dualizingModule_finite`: over a Noetherian base the relative dualizing module
  is a finite module over the target.

## References

* [Stacks Project, Tag 0BSZ](https://stacks.math.columbia.edu/tag/0BSZ)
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
  have : IsScalarTower A F.middle (Module.Dual A F.middle) := ⟨fun a c f ↦ by
    ext x
    simpa [Algebra.smul_def, mul_assoc] using map_smul f a (c * x)⟩
  have : Module.Finite A (Module.Dual A F.middle) := inferInstance
  have : Module.Finite F.middle (Module.Dual A F.middle) :=
    Module.Finite.of_restrictScalars_finite A F.middle _
  let e : dualizingModule F ≃ₗ[B] B ⊗[F.middle] Module.Dual A F.middle :=
    (TensorProduct.comm F.middle (Module.Dual A F.middle) B).toAddEquiv.linearEquiv B
  exact Module.Finite.equiv e.symm

end DCAG.Discriminant
