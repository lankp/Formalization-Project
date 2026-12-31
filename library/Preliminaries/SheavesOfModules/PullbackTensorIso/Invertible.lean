/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PullbackTensorIso/Invertible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso
public import Preliminaries.SheavesOfModules.PullbackTensorIso.PullbackStalkTensor

/-!
# The inverse image commutes with the tensor product

## Main definitions

* `DCAG.PullbackTensorIso.pullbackStalkEquiv`: the isomorphism `𝒪_{X, x} ⊗ A_{f x} ≅ (f^* A)_x`.
* `DCAG.PullbackTensorIso.pullbackTensorIso`: the isomorphism `f^*(A ⊗ B) ≅ f^* A ⊗ f^* B`, natural
  in `A` and `B`.

## Main results

* `DCAG.PullbackTensorIso.pullbackStalkEquiv_one_tmul`: the isomorphism `pullbackStalkEquiv` sends
  `1 ⊗ a_{f x}` to the germ of `f^* a`.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat
open scoped TensorProduct

universe u

namespace DCAG.PullbackTensorIso

section Algebraic

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {P : Type u} [AddCommGroup P] [Module R P] {Q : Type u} [AddCommGroup Q] [Module S Q]

/-- Two linear maps out of `S ⊗ P` are equal if they are equal on the elements `1 ⊗ p`. -/
lemma tmul_one_ext {g h : (S ⊗[R] P) →ₗ[S] Q} (H : ∀ p : P, g (1 ⊗ₜ p) = h (1 ⊗ₜ p)) :
    g = h :=
  (TensorProduct.isBaseChange R P S).algHom_ext g h H

end Algebraic

open RingedSpaceModuleAdjunction DCAG.ModuleSkyscraper

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) (x : X.carrier)

/-- The stalk of the structure sheaf at `x` as an algebra over that at `f x`. -/
abbrev commStalkAlgebra :
    Algebra (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk Y (f.hom.base x))
      (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk X x) :=
  (commStalkRingMap f x).toAlgebra

attribute [local instance] commStalkAlgebra

/-- The isomorphism of the stalk of `f^* A` with the extension of scalars of that of `A`, linear
over the stalk in commutative rings. -/
def pullbackStalkLinear (A : SheafOfModules.{u} (structureSheafRing Y)) :
    DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk X x
      ⊗[DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk Y (f.hom.base x)]
        ((ModuleCat.restrictScalars (stalkRingEquiv Y (f.hom.base x)).toRingHom).obj
          (stalkMod (structureSheafRing Y) (f.hom.base x) A))
            ≃ₗ[DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk X x]
      DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk X (pullbackSheaf f A).val x :=
  (((ModuleCat.restrictScalarsEquivalenceOfRingEquiv (stalkRingEquiv X x)).counitIso.app
          ((ModuleCat.extendScalars (commStalkRingMap f x)).obj
            ((ModuleCat.restrictScalars (stalkRingEquiv Y (f.hom.base x)).toRingHom).obj
              (stalkMod (structureSheafRing Y) (f.hom.base x) A)))).symm ≪≫
        (ModuleCat.restrictScalars (stalkRingEquiv X x).toRingHom).mapIso
          ((pullbackStalkTensorIso f x).symm.app A)).toLinearEquiv.trans
    (stalkRestrictEquiv (pullbackSheaf f A))

/-- The isomorphism `𝒪_{X, x} ⊗ A_{f x} ≅ (f^* A)_x`. -/
def pullbackStalkEquiv (A : SheafOfModules.{u} (structureSheafRing Y)) :
    DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk X x
      ⊗[DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk Y (f.hom.base x)]
        DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk Y A.val (f.hom.base x)
          ≃ₗ[DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk X x]
      DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk X (pullbackSheaf f A).val x :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl _ _)
    (stalkRestrictEquiv A)).symm.trans (pullbackStalkLinear f x A)

/-- The isomorphism `pullbackStalkEquiv` sends `1 ⊗ a_{f x}` to the germ of `f^* a`. -/
lemma pullbackStalkEquiv_one_tmul
    (A : SheafOfModules.{u} (structureSheafRing Y)) (V : Opens Y.carrier)
    (hV : f.hom.base x ∈ V) (a : A.val.obj (op V)) :
    pullbackStalkEquiv f x A
        ((1 : DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk X x) ⊗ₜ
          DCAG.SheafOfModules.TensorStalkRingedSpace.grpGerm Y A.val (f.hom.base x) V hV a) =
      DCAG.SheafOfModules.TensorStalkRingedSpace.grpGerm X (pullbackSheaf f A).val x
        ((opensMap f).obj V) hV
        (DCAG.RingedSpace.pullbackUnit f A (op V) a) :=
  pullbackStalkTensorIso_inv_app_unit f x A V hV a

variable (A B : SheafOfModules.{u} (structureSheafRing
  Y))

/-- The isomorphism `f^*(A ⊗ B) ≅ f^* A ⊗ f^* B`, natural in `A` and `B`. -/
@[stacks 01CD]
def pullbackTensorIso :
    Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor ⟨Y.presheaf, Y.IsSheaf⟩) ⋙
        DCAG.RingedSpace.pullbackFunctor f ≅
      Functor.prod (DCAG.RingedSpace.pullbackFunctor f)
          (DCAG.RingedSpace.pullbackFunctor f) ⋙
        Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩) :=
  DCAG.RingedSpace.comparisonIso f

end DCAG.PullbackTensorIso
