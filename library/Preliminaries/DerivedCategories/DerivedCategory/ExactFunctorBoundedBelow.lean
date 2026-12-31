/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/ExactFunctorBoundedBelow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
import Preliminaries.Tags.EgaSgaAttribute

/-!
# An exact functor on the bounded below derived category

## Main definitions

* `CategoryTheory.Functor.mapDerivedCategoryPlus`: the functor `D⁺(A) ⥤ D⁺(B)` induced by an exact
  functor `F : A ⥤ B`.
* `CategoryTheory.Functor.mapDerivedCategoryPlusFactorsh`: it is given by applying `F` to complexes.

## Main results

* `CategoryTheory.Functor.isIso_rightDerivedFunctorPlusUnit_of_preservesHomology`: the unit of the
  right derived functor of an exact functor is an isomorphism.
* `CategoryTheory.Functor.isRightDerivedFunctor_postcomp`: the composition of `RF` with a functor
  `G` on `D⁺(B)` is a right derived functor.

## References

* [Stacks Project, Tag 0EZF](https://stacks.math.columbia.edu/tag/0EZF)
-/

@[expose] public noncomputable section

universe u₁ v₁ w₁ u₂ v₂ w₂

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

section Exact

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The functor `D⁺(A) ⥤ D⁺(B)` induced by an exact functor `F : A ⥤ B`. -/
def mapDerivedCategoryPlus : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B :=
  DerivedCategory.TStructure.t.plus.lift (DerivedCategory.Plus.ι ⋙ F.mapDerivedCategory) (by
    intro K
    let M := DerivedCategory.Plus.Qh.objPreimage K
    let e := (F.mapDerivedCategory.mapIso
      (DerivedCategory.Plus.ι.mapIso (DerivedCategory.Plus.Qh.objObjPreimageIso K))).symm ≪≫
      F.mapDerivedCategoryFactorsh.app M.obj
    exact DerivedCategory.TStructure.t.plus.prop_of_iso e.symm
      (DerivedCategory.Plus.Qh.obj (F.mapHomotopyCategoryPlus.obj M)).property)

/-- The functor `D⁺(A) ⥤ D⁺(B)` induced by an exact functor `F` is given by applying `F` to
complexes. -/
def mapDerivedCategoryPlusFactorsh :
    DerivedCategory.Plus.Qh ⋙ F.mapDerivedCategoryPlus ≅
      F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh :=
  NatIso.ofComponents (fun K ↦ ObjectProperty.isoMk _ (F.mapDerivedCategoryFactorsh.app K.obj))
    (by intro K L f; ext; exact F.mapDerivedCategoryFactorsh.hom.naturality f.hom)

/-- The functor `D⁺(A) ⥤ D⁺(B)` induced by an exact functor `F` lifts the functor `K⁺(A) ⥤ D⁺(B)`.
-/
instance mapDerivedCategoryPlusLifting :
    Localization.Lifting DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A)
      (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) F.mapDerivedCategoryPlus :=
  ⟨F.mapDerivedCategoryPlusFactorsh⟩

end Exact

section RightDerived

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]

/-- The unit of the right derived functor of an exact functor on `D⁺(A)` is an isomorphism. -/
lemma isIso_rightDerivedFunctorPlusUnit_of_preservesHomology [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] [F.PreservesHomology] : IsIso F.rightDerivedFunctorPlusUnith := by
  apply Functor.isIso_of_isRightDerivedFunctor_of_inverts
    F.rightDerivedFunctorPlus F.rightDerivedFunctorPlusUnith
    (W := HomotopyCategory.Plus.quasiIso A)
  intro K L f hf
  suffices IsIso (DerivedCategory.Plus.ι.map
      ((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).map f)) from
    isIso_of_reflects_iso _ DerivedCategory.Plus.ι
  change IsIso (DerivedCategory.Qh.map ((F.mapHomotopyCategory (.up ℤ)).map f.hom))
  rw [DerivedCategory.isIso_Qh_map_iff]
  obtain ⟨K, hK⟩ := K
  obtain ⟨L, hL⟩ := L
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  obtain ⟨L, rfl⟩ := HomotopyCategory.quotient_obj_surjective L
  obtain ⟨g, hg⟩ := (HomotopyCategory.quotient A (.up ℤ)).map_surjective f.hom
  change HomotopyCategory.quasiIso A (.up ℤ) f.hom at hf
  rw [← hg, HomotopyCategory.quotient_map_mem_quasiIso_iff] at hf
  rw [← hg]
  change HomotopyCategory.quasiIso B (.up ℤ)
    ((HomotopyCategory.quotient B (.up ℤ)).map ((F.mapHomologicalComplex (.up ℤ)).map g))
  rw [HomotopyCategory.quotient_map_mem_quasiIso_iff]
  have : QuasiIso g := hf
  change QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map g)
  infer_instance

/-- For a functor `G` on `D⁺(B)`, the composition `RF ⋙ G` is a right derived functor. -/
instance isRightDerivedFunctor_postcomp {E : Type*} [Category* E] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] (G : DerivedCategory.Plus B ⥤ E) :
    (F.rightDerivedFunctorPlus ⋙ G).IsRightDerivedFunctor
      (Functor.whiskerRight F.rightDerivedFunctorPlusUnith G)
      (HomotopyCategory.Plus.quasiIso A) := by
  apply (HomotopyCategory.Plus.localizerMorphism_derives
    (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⋙ G)).isRightDerivedFunctor_of_isIso
  intro K
  dsimp
  infer_instance

end RightDerived

end CategoryTheory.Functor
