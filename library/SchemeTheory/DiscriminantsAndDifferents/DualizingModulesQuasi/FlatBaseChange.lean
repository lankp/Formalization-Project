/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Different/DualizingModulesQuasi/FlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.BaseChange

/-!
# Flat base change of relative dualizing modules

For a flat extension `A → A₁` of a Noetherian ring and a quasi-finite algebra `A → B`, the relative
dualizing module of `A₁ ⊗_A B` over `A₁` is the base change of the one of `B` over `A`.

## Main results

* `DCAG.Discriminant.dualizingModule_isBaseChange_of_flat`: flat base change identifies the scalar
  extension of the relative dualizing module with the relative dualizing module after base change.

## References

* [Stacks Project, Tag 0BT3](https://stacks.math.columbia.edu/tag/0BT3)
-/

@[expose] public section

open scoped TensorProduct

universe u v w x

namespace DCAG.Discriminant

/-- Flat base change identifies the scalar extension of the relative dualizing module with the
relative dualizing module after base change. -/
@[stacks 0BT3]
theorem dualizingModule_isBaseChange_of_flat
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A]
    (F : FiniteOpenFactorization.{u, v, w} A B)
    (A₁ : Type x) [CommRing A₁] [Algebra A A₁] [Module.Flat A A₁] :
    letI : Algebra B (A₁ ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
    letI : Module B
        (dualizingModule (FiniteOpenFactorization.baseChange F A₁)) :=
      Module.compHom _ (algebraMap B (A₁ ⊗[A] B))
    letI : IsScalarTower B (A₁ ⊗[A] B)
        (dualizingModule (FiniteOpenFactorization.baseChange F A₁)) :=
      IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
    IsBaseChange (A₁ ⊗[A] B) (dualizingModule.baseChange F A₁) :=
  have : Module.FinitePresentation A F.middle := Module.finitePresentation_of_finite A F.middle
  dualizingModule.isBaseChange_baseChange F A₁
    dualizingModule.dual_baseChange_isBaseChange_of_flat_finitePresentation

end DCAG.Discriminant
