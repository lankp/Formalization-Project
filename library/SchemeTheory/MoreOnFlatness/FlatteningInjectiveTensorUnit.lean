/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FlatteningInjectiveTensorUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk
public import SchemeTheory.MoreOnFlatness.WeaklyAssociatedTensorPullback

/-!
# Tensor product with the pullback of the structure sheaf

For a morphism $f : X → S$ and an $\mathcal O_X$-module $F$, the modules $F ⊗ f^* \mathcal O_S$ and
$F$ have the same weakly associated points.

## Main results

* `AlgebraicGeometry.isWeaklyAssociatedPoint_tensorPullback_structureSheaf_iff`

## References

* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
-/

@[expose] public section

open CategoryTheory TensorProduct DCAG.Divisors

universe u

namespace AlgebraicGeometry

/-- A point of `X` is weakly associated to `F ⊗ f^* 𝒪_S` if and only if it is weakly associated to
`F`. -/
theorem isWeaklyAssociatedPoint_tensorPullback_structureSheaf_iff
    {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (x : X) :
    IsWeaklyAssociatedPoint
        ((((DCAG.SheafOfModules.Tensor.sheafTensor
            ⟨((X.toLocallyRingedSpace.toRingedSpace)).presheaf,
              ((X.toLocallyRingedSpace.toRingedSpace)).IsSheaf⟩).obj (F)).obj
          (((Scheme.Modules.pullback f).obj (structureSheafModule S))))) x ↔
      IsWeaklyAssociatedPoint F x := by
  let R := S.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  let N := TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x
  let M := TopCat.Presheaf.stalk (C := Ab.{u}) (structureSheafModule S).val.presheaf (f x)
  let : Algebra R B := (f.stalkMap x).hom.toAlgebra
  let : Module R N := Module.compHom N (f.stalkMap x).hom
  have : IsScalarTower R B N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let eM : M ≃ₗ[R] R := structureSheafStalkLinearEquiv S (f x)
  exact (isWeaklyAssociatedPoint_tensorPullback_iff f F (structureSheafModule S) x).trans
    (LinearEquiv.isWeaklyAssociatedPrime_iff
      ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B N) eM).trans
        (TensorProduct.AlgebraTensorModule.rid R B N)) _)

end AlgebraicGeometry

end
