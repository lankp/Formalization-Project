/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/OnSpaceMonoidalPreadditive.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.OnSpaceMonoidal
public import Preliminaries.SheavesOfModules.TensorExactness

/-!
# The tensor product of modules on a ringed space is additive

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

universe u

namespace DCAG.SheafOfModules.OnSpace

open AlgebraicGeometry DCAG.SheafOfModules.TensorStalkRingedSpace

-- The ring sheaf of a ringed space is written `⟨X.presheaf, X.IsSheaf⟩`, whose `property` field
-- is a proof of `X.presheaf.IsSheaf` where the sheaf structure wants
-- `Presheaf.IsSheaf (JX X) X.presheaf`.  The two are the same by definition, but not at
-- `implicit` transparency, so without this the statements below are not type-correct for `rw`.
-- `AlgebraicGeometry.SheafOfModules.tensorSheafMap_zero_left` does the same.
attribute [local implicit_reducible] DCAG.SheafOfModules.Tensor.sheafTensor
  PresheafOfModules.tensorObj TopCat.Presheaf.IsSheaf

variable (X : RingedSpace.{u, u})

/-- `φ ⊗ (ψ + ψ') = φ ⊗ ψ + φ ⊗ ψ'`. -/
theorem tensorSheafMap_add_right {A B C D : SheafOfModules.{u} (structureSheafRing X)}
    (φ : A ⟶ C) (ψ ψ' : B ⟶ D) :
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}))).map
          ((φ, ψ + ψ') : (_, _) ⟶ (_, _))) =
      ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}))).map
            ((φ, ψ) : (_, _) ⟶ (_, _))) +
        ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}))).map
              ((φ, ψ') : (_, _) ⟶ (_, _))) := by
  refine (DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}) φ (ψ + ψ')).trans
    (Eq.trans ?_ (congrArg₂ (· + ·)
      (DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map
        (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}) φ ψ).symm
      (DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map
        (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}) φ ψ').symm))
  rw [show (ψ + ψ').val = ψ.val + ψ'.val from rfl, PresheafOfModules.tensorHom_add_right]
  apply CategoryTheory.Functor.map_add

/-- `(φ + φ') ⊗ ψ = φ ⊗ ψ + φ' ⊗ ψ`. -/
theorem tensorSheafMap_add_left {A B C D : SheafOfModules.{u} (structureSheafRing X)}
    (φ φ' : A ⟶ C) (ψ : B ⟶ D) :
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}))).map
          ((φ + φ', ψ) : (_, _) ⟶ (_, _))) =
      ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}))).map
            ((φ, ψ) : (_, _) ⟶ (_, _))) +
        ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}))).map
              ((φ', ψ) : (_, _) ⟶ (_, _))) := by
  refine (DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}) (φ + φ') ψ).trans
    (Eq.trans ?_ (congrArg₂ (· + ·)
      (DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map
        (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}) φ ψ).symm
      (DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map
        (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}) φ' ψ).symm))
  rw [show (φ + φ').val = φ.val + φ'.val from rfl, PresheafOfModules.tensorHom_add_left]
  apply CategoryTheory.Functor.map_add

/-- `φ ⊗ 0 = 0`. -/
theorem tensorSheafMap_zero_right {A B C D : SheafOfModules.{u} (structureSheafRing X)}
    (φ : A ⟶ C) :
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}))).map
        ((φ, (0 : B ⟶ D)) : (_, _) ⟶ (_, _))) = 0 := by
  refine (DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map
    (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}) φ (0 : B ⟶ D)).trans ?_
  rw [show (0 : B ⟶ D).val = 0 from rfl, PresheafOfModules.tensorHom_zero_right]
  exact CategoryTheory.Functor.map_zero _ _ _

attribute [local instance] monoidal

/-- The tensor product of morphisms of the monoidal structure is that of sheaves of modules. -/
theorem tensorHom_eq_tensorSheafMap {A B C D : SheafOfModules.{u} (structureSheafRing X)}
    (φ : A ⟶ C) (ψ : B ⟶ D) :
    (φ ⊗ₘ ψ) = ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}))).map
        ((φ, ψ) : (_, _) ⟶ (_, _))) := by
  have h := monoidal_tensorHom X φ ψ
  change (𝟙 _ ≫ (φ ⊗ₘ ψ) ≫ 𝟙 _) = _ at h
  rwa [Category.id_comp, Category.comp_id] at h

private theorem whiskerLeft_eq (A : SheafOfModules.{u} (structureSheafRing X))
    {B D : SheafOfModules.{u} (structureSheafRing X)} (ψ : B ⟶ D) :
    A ◁ ψ = ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}))).map
        ((𝟙 A, ψ) : (_, _) ⟶ (_, _))) :=
  (id_tensorHom A ψ).symm.trans (tensorHom_eq_tensorSheafMap X (𝟙 A) ψ)

private theorem whiskerRight_eq {A C : SheafOfModules.{u} (structureSheafRing X)} (φ : A ⟶ C)
    (B : SheafOfModules.{u} (structureSheafRing X)) :
    φ ▷ B = ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}))).map
        ((φ, 𝟙 B) : (_, _) ⟶ (_, _))) :=
  (tensorHom_id φ B).symm.trans (tensorHom_eq_tensorSheafMap X φ (𝟙 B))

/-- The tensor product is additive in each variable. -/
theorem monoidalPreadditive :
    MonoidalPreadditive (SheafOfModules.{u} (structureSheafRing X)) where
  whiskerLeft_zero {A _ _} :=
    (whiskerLeft_eq X A 0).trans (tensorSheafMap_zero_right X (𝟙 A))
  zero_whiskerRight {A _ _} := (whiskerRight_eq X 0 A).trans
    (AlgebraicGeometry.SheafOfModules.tensorSheafMap_zero_left X (𝟙 A))
  whiskerLeft_add {A _ _} f g := (whiskerLeft_eq X A (f + g)).trans
    ((tensorSheafMap_add_right X (𝟙 A) f g).trans
      (congrArg₂ (· + ·) (whiskerLeft_eq X A f) (whiskerLeft_eq X A g)).symm)
  add_whiskerRight {A _ _} f g := (whiskerRight_eq X (f + g) A).trans
    ((tensorSheafMap_add_left X f g (𝟙 A)).trans
      (congrArg₂ (· + ·) (whiskerRight_eq X f A) (whiskerRight_eq X g A)).symm)

end DCAG.SheafOfModules.OnSpace
