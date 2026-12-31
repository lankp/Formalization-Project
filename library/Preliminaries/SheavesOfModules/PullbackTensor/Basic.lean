/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PullbackTensor/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso

/-!
# Stalks of tensor products and of inverse images

## Main definitions

* `DCAG.RingedSpace.tensorStalkEquiv`: the isomorphism `(A ⊗ B)_x ≅ A_x ⊗ B_x`.
* `DCAG.RingedSpace.PullbackStalkFormula`: the stalk of `f^* G` at `x` is the extension of scalars
  of `G_{f x}`, for every `G` and `x`.

## Main results

* `DCAG.RingedSpace.tensorStalkEquiv_germ`: the isomorphism `tensorStalkEquiv` sends the germ of
  `m ⊗ n` to `m_x ⊗ n_x`.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public section

attribute [local instance_reducible] TopCat.Sheaf CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace PresheafOfModules Opposite
open scoped TensorProduct
universe u
namespace DCAG.RingedSpace
open DCAG.SheafOfModules.TensorStalkRingedSpace RingedSpaceModuleAdjunction

/-- The structure of `𝒪_{X, x}`-module on the stalk of a module over
`DCAG.RingedSpace.structureRingSheaf`. -/
noncomputable instance stalkModuleStructureRingSheaf {X : RingedSpace.{u, u}}
    (A : SheafOfModules.{u} (structureRingSheaf X)) (x : X.carrier) :
    Module (ringStalk X x) (grpStalk X A.val x) :=
  DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule X A.val x

section TensorStalk
variable {X : RingedSpace.{u, u}} (x : X.carrier)
  (A B : SheafOfModules.{u} (structureRingSheaf X))

/-- The isomorphism `(A ⊗ B)_x ≅ A_x ⊗ B_x`. -/
noncomputable def tensorStalkEquiv :
    letI := stalkModuleStructureRingSheaf (X := X)
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨(X).presheaf, (X).IsSheaf⟩).obj A).obj B) x
    grpStalk X (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨(X).presheaf, (X).IsSheaf⟩).obj A).obj B).val x
      ≃ₗ[ringStalk X x]
      grpStalk X A.val x ⊗[ringStalk X x] grpStalk X B.val x :=
  tensorStalkIso X x A B

/-- The isomorphism `tensorStalkEquiv` sends the germ of `m ⊗ n` to `m_x ⊗ n_x`. -/
lemma tensorStalkEquiv_germ (U : Opens X.carrier) (hx : x ∈ U)
    (m : A.val.obj (op U)) (n : B.val.obj (op U)) :
    tensorStalkEquiv x A B
        (grpGerm X (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨(X).presheaf, (X).IsSheaf⟩).obj A).obj B).val
          x U hx
          (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction X.sheaf).unit.app
            (PresheafOfModules.tensorObj A.val B.val)) (op U) (m ⊗ₜ n))) =
      grpGerm X A.val x U hx m ⊗ₜ[ringStalk X x] grpGerm X B.val x U hx n :=
  tensorStalkIso_germ X x A B U hx m n

end TensorStalk

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The stalk of `f^* G` at `x` is the extension of scalars of `G_{f x}`, for every `G` and `x`. -/
def PullbackStalkFormula : Prop :=
  ∀ (G : SheafOfModules.{u} (structureRingSheaf Y)) (x : X.carrier),
    letI : Algebra (ringStalk Y (f.hom.base x)) (ringStalk X x) :=
      (f.hom.stalkMap x).hom.toAlgebra
    ∃ e : grpStalk X ((pullbackFunctor f).obj G).val x ≃ₗ[ringStalk X x]
        TensorProduct (ringStalk Y (f.hom.base x)) (ringStalk X x)
          (grpStalk Y G.val (f.hom.base x)),
      ∀ (V : Opens Y.carrier) (hx : f.hom.base x ∈ V) (s : G.val.obj (op V)),
        e (grpGerm X ((pullbackFunctor f).obj G).val x ((opensMap f).obj V) hx
            (pullbackUnit f G (op V) s)) =
          (1 : ringStalk X x) ⊗ₜ[ringStalk Y (f.hom.base x)]
            grpGerm Y G.val (f.hom.base x) V hx s

/-- The statement of `PullbackStalkFormula` for Mathlib's structure of module on the stalk. -/
def PullbackStalkFormula' : Prop :=
  ∀ (G : SheafOfModules.{u} (structureRingSheaf Y)) (x : X.carrier),
    letI : Algebra (ringStalk Y (f.hom.base x)) (ringStalk X x) :=
      (f.hom.stalkMap x).hom.toAlgebra
    letI : Module (ringStalk Y (f.hom.base x)) (grpStalk Y G.val (f.hom.base x)) :=
      G.val.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier (f.hom.base x)
    letI : Module (ringStalk X x) (grpStalk X ((pullbackFunctor f).obj G).val x) :=
      ((pullbackFunctor f).obj
        G).val.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier x
    ∃ e : grpStalk X ((pullbackFunctor f).obj G).val x ≃ₗ[ringStalk X x]
        TensorProduct (ringStalk Y (f.hom.base x)) (ringStalk X x)
          (grpStalk Y G.val (f.hom.base x)),
      ∀ (V : Opens Y.carrier) (hx : f.hom.base x ∈ V) (s : G.val.obj (op V)),
        e (grpGerm X ((pullbackFunctor f).obj G).val x ((opensMap f).obj V) hx
            (pullbackUnit f G (op V) s)) =
          (1 : ringStalk X x) ⊗ₜ[ringStalk Y (f.hom.base x)]
            grpGerm Y G.val (f.hom.base x) V hx s

end DCAG.RingedSpace

end
