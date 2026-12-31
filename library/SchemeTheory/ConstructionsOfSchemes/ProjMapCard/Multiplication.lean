/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjMapCard/Multiplication.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible

/-!
# Morphisms out of the pullback of a tensor product

## Main results

* `DCAG.AlgebraicGeometry.ProjMapCard.pullbackTensor_hom_ext`: a morphism out of `f^*(P ⊗ Q)` is
  determined by its values on the images of the local sections `x ⊗ y`.
* `DCAG.AlgebraicGeometry.ProjMapCard.comparison_pullbackUnit_tensorSheafUnit`: the comparison
  `f^*(P ⊗ Q) ≅ f^*P ⊗ f^*Q` on such an image.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry TopologicalSpace CategoryTheory Opposite
open DCAG.RingedSpace PresheafOfModules RingedSpaceModuleAdjunction
open scoped TensorProduct

namespace DCAG.AlgebraicGeometry.ProjMapCard

universe u w w'

section Generic

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  (P Q : SheafOfModules.{u} (structureRingSheaf Y))

/-- The adjoint transpose of `α : f^*P ⟶ R` at a section `t` of `P` is the value of `α` on the image
of `t`. -/
theorem homEquiv_app_pullbackUnit {R : SheafOfModules.{u} (structureRingSheaf X)}
    (α : (pullbackFunctor f).obj P ⟶ R) (U : (Opens Y.carrier)ᵒᵖ) (t : P.val.obj U) :
    Hom.app ((pullbackAdjunction f).homEquiv P R α).val U t =
      Hom.app α.val ((opensMap f).op.obj U) (pullbackUnit f P U t) :=
  (congrArg (fun φ ↦ Hom.app (SheafOfModules.Hom.val φ) U t) (Adjunction.homEquiv_unit ..)).trans
    rfl

/-- Two morphisms out of `f^*(P ⊗ Q)` are equal if they agree on the images of all local sections
`x ⊗ y`. -/
theorem pullbackTensor_hom_ext {R : SheafOfModules.{u} (structureRingSheaf X)}
    (α β : (pullbackFunctor f).obj (((Functor.uncurry.obj
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨((Y)).presheaf, ((Y)).IsSheaf⟩))).obj (P, Q)) ⟶ R)
    (h : ∀ (U : Opens Y.carrier) (x : P.val.obj (op U)) (y : Q.val.obj (op U)),
      Hom.app α.val (op ((opensMap f).obj U))
          (pullbackUnit f (((Functor.uncurry.obj
            (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            ⟨((Y)).presheaf, ((Y)).IsSheaf⟩))).obj (P, Q)) (op U)
            (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
              ⟨(Y).presheaf, (Y).IsSheaf⟩).unit.app
              (PresheafOfModules.tensorObj (O := (Y).presheaf) (P).val (Q).val)) (op U) (x ⊗ₜ y))) =
        Hom.app β.val (op ((opensMap f).obj U))
          (pullbackUnit f (((Functor.uncurry.obj
            (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            ⟨((Y)).presheaf, ((Y)).IsSheaf⟩))).obj (P, Q)) (op U)
            (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
              ⟨(Y).presheaf, (Y).IsSheaf⟩).unit.app
              (PresheafOfModules.tensorObj (O := (Y).presheaf) (P).val (Q).val)) (op U)
              (x ⊗ₜ y)))) :
    α = β := by
  refine ((pullbackAdjunction f).homEquiv _ _).injective ?_
  refine DCAG.SheafOfModules.Tensor.sheafification_hom_ext
    (PresheafOfModules.tensorObj_hom_ext fun U x y ↦ ?_)
  exact (homEquiv_app_pullbackUnit f _ α U _).trans
    ((h U.unop x y).trans (homEquiv_app_pullbackUnit f _ β U _).symm)

/-- The comparison `f^*(P ⊗ Q) ≅ f^*P ⊗ f^*Q` of [Stacks, Tag 01CD] sends the image of `x ⊗ y` to
the tensor product of the images of `x` and `y`. -/
theorem comparison_pullbackUnit_tensorSheafUnit (U : Opens Y.carrier)
    (x : P.val.obj (op U)) (y : Q.val.obj (op U)) :
    Hom.app ((DCAG.PullbackTensorIso.pullbackTensorIso f).hom.app (P, Q)).val
        (op ((opensMap f).obj U))
        (pullbackUnit f (((Functor.uncurry.obj
          (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨((Y)).presheaf, ((Y)).IsSheaf⟩))).obj (P, Q)) (op U)
          (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
            ⟨(Y).presheaf, (Y).IsSheaf⟩).unit.app
            (PresheafOfModules.tensorObj (O := (Y).presheaf) (P).val (Q).val)) (op U) (x ⊗ₜ y))) =
      Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
        ⟨(X).presheaf, (X).IsSheaf⟩).unit.app
        (PresheafOfModules.tensorObj (O := (X).presheaf) (((pullbackFunctor f).obj P)).val
        (((pullbackFunctor f).obj Q)).val))
        (op ((opensMap f).obj U))
        (pullbackUnit f P (op U) x ⊗ₜ pullbackUnit f Q (op U) y) :=
  (DCAG.PullbackTensorIso.comparison_val_app_pullbackUnit f P Q U _).trans
    (comparison_homEquiv_unit_tmul f P Q (op U) x y)

end Generic

end DCAG.AlgebraicGeometry.ProjMapCard
