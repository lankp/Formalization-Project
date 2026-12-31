/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TensorSheafSpellingIso/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalInduced
public import Preliminaries.SheavesOfModules.SheafInternalHom.Basic
public import SchemeTheory.LimitsOfSchemes.SchemeRestriction

/-!
# The monoidal product of sheaves of modules is the tensor product sheaf

## Main definitions

* `DCAG.TensorSheafSpellingIso.sheafifyMonoidal`: Module sheafification is a monoidal functor for
  `DCAG.SheafOfModules.monoidalCategory`.
* `DCAG.TensorSheafSpellingIso.tensorSheafIsoMonoidal`: the monoidal product of sheaves of modules
  is the tensor product sheaf.
* `DCAG.TensorSheafSpellingIso.monoidalTensorIso`: the monoidal product on `X.Modules` is the
  canonical sheaf tensor.

## Main results

* `DCAG.TensorSheafSpellingIso.tensorSheafIsoMonoidal_naturality`: `tensorSheafIsoMonoidal` is
  natural in both module arguments against the native bifunctor.
* `DCAG.TensorSheafSpellingIso.monoidalTensorIso_naturality`: `monoidalTensorIso` is natural in both
  module arguments against the native bifunctor.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry

universe v u w

namespace DCAG.TensorSheafSpellingIso

/-! ### The monoidal product is the tensor product sheaf -/

section Monoidal

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] DCAG.SheafOfModules.monoidalCategory
attribute [local implicit_reducible] DCAG.SheafOfModules.TensorSheafification.structureSheaf
  PresheafOfModules.toPresheaf PresheafOfModulesOfCommRing.Monoidal.tensorObj

/-- Module sheafification is a monoidal functor for `DCAG.SheafOfModules.monoidalCategory`. -/
@[instance_reducible]
noncomputable def sheafifyMonoidal : (DCAG.SheafOfModules.sheafifyFunctor 𝒪 h𝒪).Monoidal := by
  change (Localization.Monoidal.toMonoidalCategory
    (DCAG.SheafOfModules.sheafifyFunctor 𝒪 h𝒪)
    (DCAG.SheafOfModules.localIso (J := J) 𝒪)
    (DCAG.SheafOfModules.sheafifyUnitIso 𝒪 h𝒪)).Monoidal
  infer_instance

attribute [local instance] sheafifyMonoidal

/-- The monoidal product of sheaves of modules is the tensor product sheaf. -/
def tensorSheafIsoMonoidal (F G : SheafOfModules.{w}
  (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)) :
    F ⊗ G ≅ ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).obj F).obj G :=
  DCAG.SheafOfModules.tensorObjIso 𝒪 h𝒪 F G

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- `tensorSheafIsoMonoidal` is natural in both module arguments against the native bifunctor. -/
theorem tensorSheafIsoMonoidal_naturality
    {F F' G G' : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪
      h𝒪)}
    (f : F ⟶ F') (g : G ⟶ G') :
    (f ⊗ₘ g) ≫ (tensorSheafIsoMonoidal 𝒪 h𝒪 F' G').hom
      = (tensorSheafIsoMonoidal 𝒪 h𝒪 F G).hom
          ≫ (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
              ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩)).map
                (X := (F, G)) (Y := (F', G')) (f, g) := by
  unfold tensorSheafIsoMonoidal
  have naturality := DCAG.SheafOfModules.tensorObjIso_naturality 𝒪 h𝒪
    (M := F) (M' := F') (N := G) (N' := G') f g
  have mapEquality := DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map
    ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩
    (left := F) (left' := F') (right := G) (right' := G') f g
  exact naturality.trans
    (congrArg (fun morphism ↦ (DCAG.SheafOfModules.tensorObjIso 𝒪 h𝒪 F G).hom ≫ morphism)
      mapEquality.symm)

end Monoidal

/-! ### The consequence for a scheme -/

section Scheme

variable (X : Scheme.{u})

attribute [local instance] DCAG.SheafInternalHom.schemeMonoidalCategory
attribute [local implicit_reducible] TopCat.Presheaf.IsSheaf TopCat.Sheaf

/-- The monoidal product on `X.Modules` is the canonical sheaf tensor. -/
def monoidalTensorIso (A B : X.Modules) :
    A ⊗ B ≅ ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj A).obj B :=
  tensorSheafIsoMonoidal X.presheaf
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) A B

/-- `monoidalTensorIso` is natural in both module arguments against the native bifunctor. -/
theorem monoidalTensorIso_naturality {A A' B B' : X.Modules} (f : A ⟶ A') (g : B ⟶ B') :
    (f ⊗ₘ g) ≫ (monoidalTensorIso X A' B').hom
      = (monoidalTensorIso X A B).hom ≫
          (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩)).map
              (X := (A, B)) (Y := (A', B')) (f, g) :=
  tensorSheafIsoMonoidal_naturality X.presheaf
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X)
    (F := A) (F' := A') (G := B) (G' := B') f g

end Scheme

end DCAG.TensorSheafSpellingIso

end
