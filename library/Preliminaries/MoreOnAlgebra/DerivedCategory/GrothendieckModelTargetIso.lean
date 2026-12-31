/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/GrothendieckModelTargetIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.GrothendieckModel

/-!
# Two models of the derived category as targets of a functor

Let `C` be a Grothendieck abelian category that is locally small in the universe `w`, and let
`G : C₁ ⥤ C` be an exact functor. The functor from `D(C₁)` to the standard derived category of `C`,
composed with the equivalence `grothendieckModelEquiv C`, is the functor from `D(C₁)` to the derived
category of `C` with morphisms in `w`.

## Main definitions

* `DCAG.Injectives.mapDerivedCategoryTargetModelIso`: this isomorphism.
* `DCAG.Injectives.isoOfTargetModelIso`: an isomorphism of values in the second derived category
  gives one in the first.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v u w' v₂ u₂

namespace DCAG.Injectives

variable (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

attribute [local instance] locallySmall_standardDerivedCategory

variable {C₁ : Type u₂} [Category.{v₂} C₁] [Abelian C₁] [hd₁ : HasDerivedCategory.{w'} C₁]
  (G : C₁ ⥤ C) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The functor from `D(C₁)` to the standard derived category of `C` given by `G`, composed with the
equivalence `grothendieckModelEquiv C`, is that to the derived category with morphisms in `w`. -/
def mapDerivedCategoryTargetModelIso :
    @Functor.mapDerivedCategory C₁ _ _ hd₁ C _ _ (HasDerivedCategory.standard C) G _ _ _ ⋙
        (grothendieckModelEquiv.{w} C).functor ≅
      @Functor.mapDerivedCategory C₁ _ _ hd₁ C _ _
        (hasDerivedCategoryOfIsGrothendieckAbelian.{w} C) G _ _ _ :=
  letI inst := hasDerivedCategoryOfIsGrothendieckAbelian.{w} C
  letI model : CochainComplex C₁ ℤ ⥤ @DerivedCategory C _ _ inst :=
    G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ @DerivedCategory.Q C _ _ inst
  letI : Localization.Lifting (@DerivedCategory.Q C₁ _ _ hd₁)
      (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) model
      (@Functor.mapDerivedCategory C₁ _ _ hd₁ C _ _ (HasDerivedCategory.standard C) G _ _ _ ⋙
        (grothendieckModelEquiv.{w} C).functor) :=
    ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
        (@Functor.mapDerivedCategoryFactors C₁ _ _ hd₁ C _ _ (HasDerivedCategory.standard C)
          G _ _ _) (grothendieckModelEquiv.{w} C).functor ≪≫ Functor.associator _ _ _⟩
  Localization.liftNatIso (@DerivedCategory.Q C₁ _ _ hd₁)
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) model model
    (@Functor.mapDerivedCategory C₁ _ _ hd₁ C _ _ (HasDerivedCategory.standard C) G _ _ _ ⋙
      (grothendieckModelEquiv.{w} C).functor)
    (@Functor.mapDerivedCategory C₁ _ _ hd₁ C _ _ inst G _ _ _) (Iso.refl _)

/-- An isomorphism between values of two exact functors in the derived category of `C` with
morphisms in `w` gives one between their values in the standard derived category. -/
def isoOfTargetModelIso {C₂ : Type*} [Category C₂] [Abelian C₂] [hd₂ : HasDerivedCategory C₂]
    (G₂ : C₂ ⥤ C) [G₂.Additive] [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂]
    (K : @DerivedCategory C₁ _ _ hd₁) (L : @DerivedCategory C₂ _ _ hd₂)
    (e : (@Functor.mapDerivedCategory C₁ _ _ hd₁ C _ _
        (hasDerivedCategoryOfIsGrothendieckAbelian.{w} C) G _ _ _).obj K ≅
      (@Functor.mapDerivedCategory C₂ _ _ hd₂ C _ _
        (hasDerivedCategoryOfIsGrothendieckAbelian.{w} C) G₂ _ _ _).obj L) :
    (@Functor.mapDerivedCategory C₁ _ _ hd₁ C _ _ (HasDerivedCategory.standard C) G _ _ _).obj K ≅
      (@Functor.mapDerivedCategory C₂ _ _ hd₂ C _ _ (HasDerivedCategory.standard C)
        G₂ _ _ _).obj L :=
  (grothendieckModelEquiv.{w} C).fullyFaithfulFunctor.preimageIso
    ((mapDerivedCategoryTargetModelIso C G).app K ≪≫ e ≪≫
      ((mapDerivedCategoryTargetModelIso C G₂).app L).symm)

end DCAG.Injectives
