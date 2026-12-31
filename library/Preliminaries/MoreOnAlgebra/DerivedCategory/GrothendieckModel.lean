/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/GrothendieckModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.DerivedCategory.Existence
public import Preliminaries.Injectives.KInjective.Enlargement

/-!
# Two models of the derived category of a Grothendieck abelian category

The derived category of an abelian category `C` depends on the choice of a localization. Let `C` be
a Grothendieck abelian category that is locally small in the universe `w`. Its standard derived
category has morphisms in `max u v`, and `DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian`
gives one with morphisms in `w` ([Stacks, Tag 079Q]). The second arises from the first by shrinking
the sets of morphisms. So the two are equivalent by a functor that is the identity on objects, and
the functor induced by an exact functor has the same values on both.

## Main definitions

* `DCAG.Injectives.grothendieckModelEquiv`: the equivalence of the two derived categories.
* `DCAG.Injectives.mapDerivedCategoryModelIso`: the functors on the two derived categories induced
  by an exact functor agree.
* `DCAG.Injectives.mapDerivedCategoryObjIso`: the same at an object.

## References

* [Stacks Project, Tag 079Q](https://stacks.math.columbia.edu/tag/079Q)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v u w' v₂ u₂

namespace DCAG.Injectives

variable (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

/-- The standard derived category of a Grothendieck abelian category that is locally small in `w` is
locally small in `w`. -/
theorem locallySmall_standardDerivedCategory :
    LocallySmall.{w} (@DerivedCategory C _ _ (HasDerivedCategory.standard C)) :=
  let := hasDerivedCategoryOfIsGrothendieckAbelian.{w} C
  MorphismProperty.locallySmall_of_hasLocalization
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (@DerivedCategory.Q C _ _ (HasDerivedCategory.standard C))

attribute [local instance] locallySmall_standardDerivedCategory

/-- The equivalence between the standard derived category of a Grothendieck abelian category and
that with morphisms in `w`. It is the identity on objects. -/
def grothendieckModelEquiv :
    @DerivedCategory C _ _ (HasDerivedCategory.standard C) ≌
      @DerivedCategory C _ _ (hasDerivedCategoryOfIsGrothendieckAbelian.{w} C) :=
  ShrinkHoms.equivalence _

/-- The equivalence of the two derived categories commutes with the localization functors. -/
theorem grothendieckModelEquiv_comp_Q :
    (@DerivedCategory.Q C _ _ (HasDerivedCategory.standard C)) ⋙
        (grothendieckModelEquiv.{w} C).functor =
      @DerivedCategory.Q C _ _ (hasDerivedCategoryOfIsGrothendieckAbelian.{w} C) := rfl

variable {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [hd₂ : HasDerivedCategory.{w'} C₂]
  (F : C ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The functor on the standard derived category induced by an exact functor is the composite of the
equivalence with that on the derived category with morphisms in `w`. -/
def mapDerivedCategoryModelIso :
    @Functor.mapDerivedCategory C _ _ (HasDerivedCategory.standard C) C₂ _ _ hd₂ F _ _ _ ≅
      (grothendieckModelEquiv.{w} C).functor ⋙
        @Functor.mapDerivedCategory C _ _
          (hasDerivedCategoryOfIsGrothendieckAbelian.{w} C) C₂ _ _ hd₂ F _ _ _ :=
  letI inst := hasDerivedCategoryOfIsGrothendieckAbelian.{w} C
  letI model : CochainComplex C ℤ ⥤ @DerivedCategory C₂ _ _ hd₂ :=
    F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ @DerivedCategory.Q C₂ _ _ hd₂
  letI : Localization.Lifting (@DerivedCategory.Q C _ _ (HasDerivedCategory.standard C))
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) model
      ((grothendieckModelEquiv.{w} C).functor ⋙
        @Functor.mapDerivedCategory C _ _ inst C₂ _ _ hd₂ F _ _ _) :=
    ⟨@Functor.mapDerivedCategoryFactors C _ _ inst C₂ _ _ hd₂ F _ _ _⟩
  Localization.liftNatIso (@DerivedCategory.Q C _ _ (HasDerivedCategory.standard C))
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) model model
    (@Functor.mapDerivedCategory C _ _ (HasDerivedCategory.standard C) C₂ _ _ hd₂ F _ _ _)
    ((grothendieckModelEquiv.{w} C).functor ⋙
      @Functor.mapDerivedCategory C _ _ inst C₂ _ _ hd₂ F _ _ _) (Iso.refl _)

/-- The functors on the two derived categories induced by an exact functor have isomorphic values at
every object. -/
def mapDerivedCategoryObjIso
    (Z : @DerivedCategory C _ _ (HasDerivedCategory.standard C)) :
    (@Functor.mapDerivedCategory C _ _ (HasDerivedCategory.standard C) C₂ _ _ hd₂ F _ _ _).obj Z ≅
      (@Functor.mapDerivedCategory C _ _
        (hasDerivedCategoryOfIsGrothendieckAbelian.{w} C) C₂ _ _ hd₂ F _ _ _).obj Z :=
  (mapDerivedCategoryModelIso C F).app Z

end DCAG.Injectives
