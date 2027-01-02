/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GradedSectionRing/Preadditive.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Presheaf.MonoidalClosed
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf

/-!
# Biadditivity of the tensor product of sheaves of modules

## Main definitions

* `CategoryTheory.tensorLeftIsoOfAdditiveSection`: tensoring on the left with `X : D`, computed in
  `C` and transported back: if `ι` is a section of a monoidal functor `L`, then `- ↦ X ⊗ -` is
  isomorphic to `- ↦ L (ι X ⊗ ι -)`.
* `CategoryTheory.tensorRightIsoOfAdditiveSection`: tensoring on the right with `X : D`, computed in
  `C` and transported back: if `ι` is a section of a monoidal functor `L`, then `- ↦ - ⊗ X` is
  isomorphic to `- ↦ L (ι - ⊗ ι X)`.
* `DCAG.SheafOfModules.sheafifySection`: the right adjoint of the sheafification adjunction is a
  section of sheafification: the counit of the adjunction, as an isomorphism from the composite to
  the identity functor.

## Main results

* `CategoryTheory.tensorLeft_additive_of_additiveSection`: if `L` is an additive monoidal functor
  out of a monoidal preadditive category with an additive section `ι`, then tensoring on the left
  with any `X : D` is additive.
* `CategoryTheory.tensorRight_additive_of_additiveSection`: if `L` is an additive monoidal functor
  out of a monoidal preadditive category with an additive section `ι`, then tensoring on the right
  with any `X : D` is additive.
* `CategoryTheory.monoidalPreadditive_of_additiveSection`: Transport of biadditivity along an
  additive monoidal functor with an additive section.
* `PresheafOfModules.monoidalPreadditive`: the tensor product of sheaves of modules is biadditive:
  the monoidal structure `monoidalCategory` on sheaves of modules is
  `CategoryTheory.MonoidalPreadditive`.
* `DCAG.SheafOfModules.instMonoidalSheafifyFunctor`: sheafification of presheaves of modules is a
  monoidal functor for `monoidalCategory`.
* `DCAG.SheafOfModules.sheafifyFunctor_additive`: sheafification of presheaves of modules is an
  additive functor.
* `DCAG.SheafOfModules.monoidalPreadditive`: **The tensor product of sheaves of modules is
  biadditive**: the monoidal structure `monoidalCategory` on sheaves of modules is
  `CategoryTheory.MonoidalPreadditive`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Category

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

section AdditiveSection

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D] [MonoidalCategory C] [MonoidalCategory D]
  (L : C ⥤ D) [L.Monoidal] [L.Additive] (ι : D ⥤ C) (hι : ι.Additive) (c : ι ⋙ L ≅ 𝟭 D)

/-- Tensoring on the left with `X : D`, computed in `C` and transported back: if `ι` is a section of
a monoidal functor `L`, then `- ↦ X ⊗ -` is isomorphic to `- ↦ L (ι X ⊗ ι -)`. -/
noncomputable def tensorLeftIsoOfAdditiveSection (X : D) :
    tensorLeft X ≅ ι ⋙ tensorLeft (ι.obj X) ⋙ L :=
  (curriedTensor D).mapIso (c.app X).symm ≪≫
    (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight c.symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft ι (Functor.Monoidal.commTensorLeft L (ι.obj X))

/-- Tensoring on the right with `X : D`, computed in `C` and transported back: if `ι` is a section
of a monoidal functor `L`, then `- ↦ - ⊗ X` is isomorphic to `- ↦ L (ι - ⊗ ι X)`. -/
noncomputable def tensorRightIsoOfAdditiveSection (X : D) :
    tensorRight X ≅ ι ⋙ tensorRight (ι.obj X) ⋙ L :=
  (curriedTensor D).flip.mapIso (c.app X).symm ≪≫
    (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight c.symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft ι (Functor.Monoidal.commTensorRight L (ι.obj X))

variable [MonoidalPreadditive C]

include L hι c in
/-- If `L` is an additive monoidal functor out of a monoidal preadditive category with an additive
section `ι`, then tensoring on the left with any `X : D` is additive. -/
lemma tensorLeft_additive_of_additiveSection (X : D) : (tensorLeft X).Additive :=
  let := hι
  Functor.additive_of_iso (tensorLeftIsoOfAdditiveSection L ι c X).symm

include L hι c in
/-- If `L` is an additive monoidal functor out of a monoidal preadditive category with an additive
section `ι`, then tensoring on the right with any `X : D` is additive. -/
lemma tensorRight_additive_of_additiveSection (X : D) : (tensorRight X).Additive :=
  let := hι
  Functor.additive_of_iso (tensorRightIsoOfAdditiveSection L ι c X).symm

include L hι c in
/-- Transport of biadditivity along an additive monoidal functor with an additive section. -/
theorem monoidalPreadditive_of_additiveSection : MonoidalPreadditive D := by
  have := tensorLeft_additive_of_additiveSection L ι hι c
  have := tensorRight_additive_of_additiveSection L ι hι c
  exact
    { whiskerLeft_zero := (tensorLeft _).map_zero _ _
      zero_whiskerRight := (tensorRight _).map_zero _ _
      whiskerLeft_add := fun _ _ ↦ (tensorLeft _).map_add
      add_whiskerRight := fun _ _ ↦ (tensorRight _).map_add }

end AdditiveSection

end CategoryTheory

namespace PresheafOfModules

universe u

variable {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}

/-- The tensor product of sheaves of modules is biadditive: the monoidal structure
`monoidalCategory` on sheaves of modules is `CategoryTheory.MonoidalPreadditive`. -/
noncomputable instance monoidalPreadditive :
    MonoidalPreadditive (PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat.{u} RingCat.{u})) where
  whiskerLeft_zero := by
    intros; ext1 U; exact MonoidalPreadditive.whiskerLeft_zero (C := ModuleCat (R.obj U))
  zero_whiskerRight := by
    intros; ext1 U; exact MonoidalPreadditive.zero_whiskerRight (C := ModuleCat (R.obj U))
  whiskerLeft_add := by
    intros; ext1 U; exact MonoidalPreadditive.whiskerLeft_add (C := ModuleCat (R.obj U)) _ _
  add_whiskerRight := by
    intros; ext1 U; exact MonoidalPreadditive.add_whiskerRight (C := ModuleCat (R.obj U)) _ _

end PresheafOfModules

namespace DCAG.SheafOfModules

universe v u w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] monoidalCategory

/-- Sheafification of presheaves of modules is a monoidal functor for `monoidalCategory`. -/
noncomputable instance instMonoidalSheafifyFunctor : (sheafifyFunctor 𝒪 h𝒪).Monoidal :=
  inferInstanceAs ((Localization.Monoidal.toMonoidalCategory
    (sheafifyFunctor 𝒪 h𝒪) (localIso (J := J) 𝒪) (sheafifyUnitIso 𝒪 h𝒪)).Monoidal)

omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- Sheafification of presheaves of modules is an additive functor. -/
instance sheafifyFunctor_additive : (sheafifyFunctor 𝒪 h𝒪).Additive :=
  (DCAG.SheafOfModules.TensorSheafification.sheafifyAdjunction 𝒪 h𝒪).left_adjoint_additive

omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The right adjoint of the sheafification adjunction is a section of sheafification: the counit of
the adjunction, as an isomorphism from the composite to the identity functor. -/
noncomputable def sheafifySection :
    (SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪) ⋙
        PresheafOfModules.restrictScalars (𝟙
          (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj)) ⋙
      sheafifyFunctor 𝒪 h𝒪 ≅ 𝟭 _ :=
  asIso (DCAG.SheafOfModules.TensorSheafification.sheafifyAdjunction 𝒪 h𝒪).counit

/-- **The tensor product of sheaves of modules is biadditive**: the monoidal structure
`monoidalCategory` on sheaves of modules is `CategoryTheory.MonoidalPreadditive`. -/
theorem monoidalPreadditive :
    MonoidalPreadditive (SheafOfModules.{w}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)) :=
  monoidalPreadditive_of_additiveSection (sheafifyFunctor 𝒪 h𝒪)
    (SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪) ⋙
      PresheafOfModules.restrictScalars (𝟙
        (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj))
    (inferInstanceAs (SheafOfModules.forget
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪) ⋙
      PresheafOfModules.restrictScalars (𝟙
        (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj)).Additive)
    (sheafifySection 𝒪 h𝒪)

end DCAG.SheafOfModules

end
