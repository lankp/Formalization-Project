/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorModels
public import Preliminaries.CohomologyOnSites.DerivedPullback.PullbackTensorComplexCoherence

/-!
# Tensor products and pull-backs of K-flat complexes in a general form

A functor `F` between monoidal categories with morphisms `F(K ⊗ M) ⟶ F(K) ⊗ F(M)` restricts to full
subcategories that are closed under tensor products and preserved by `F`; an equation with the
associators passes to them. The pull-back `f^*` on K-flat complexes of flat modules is a case.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackOfToposHom.modelTensor`, `modelPullback`, `modelMap`: the tensor
  product, the functor `f^*` and the morphism `f^*(K ⊗ M) ⟶ f^*K ⊗ f^*M`.

## Implementation notes

They are equal by definition to `flatTensor`, `flatPullback` and `flatPullbackTensor`. The general
form keeps the total complexes folded, which a comparison of composites needs.

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open CochainComplex.KFlatBifunctor (KFlat)
open DCAG.Sheaves.DerivedPullback
open DCAG.Sheaves.DerivedPullback.KFlatPullbackOfToposHom (pullbackComplex
  isFlat_pullbackComplex_X)
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

namespace DCAG.Cohomology.DerivedPullbackOfToposHom

universe u c c'

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] hasLeftDerivedFunctor_pullbackOnHomotopy

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  CochainComplex.symmetricCategory

variable {X : RingedTopos.{u, c, u}} {Y : RingedTopos.{u, c', u}}
  [X.J.HasSheafCompose (forget RingCat.{u})] [Y.J.HasSheafCompose (forget RingCat.{u})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{u})] [Y.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify X.J (Type u)] [HasSheafify Y.J (Type u)]
  (f : RingedToposHom X Y)

section FullSubcategory

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {P : ObjectProperty C} {Q : ObjectProperty D} (hP : ∀ {K M}, P K → P M → P (K ⊗ M))
  (hQ : ∀ {K M}, Q K → Q M → Q (K ⊗ M)) (F : C ⥤ D) (hF : ∀ K, P K → Q (F.obj K))
  (μ : ∀ K M : C, F.obj (K ⊗ M) ⟶ F.obj K ⊗ F.obj M)

/-- The tensor product on a full subcategory. -/
def subTensor (K M : P.FullSubcategory) : P.FullSubcategory :=
  ⟨K.obj ⊗ M.obj, hP K.property M.property⟩

/-- The associator on a full subcategory. -/
def subAssoc (K M N : P.FullSubcategory) :
    subTensor hP (subTensor hP K M) N ⟶ subTensor hP K (subTensor hP M N) :=
  ObjectProperty.homMk (α_ K.obj M.obj N.obj).hom

/-- The morphism `K₁ ⊗ M ⟶ K₂ ⊗ M` for `K₁ ⟶ K₂`. -/
def subRight {K₁ K₂ : P.FullSubcategory} (g : K₁ ⟶ K₂) (M : P.FullSubcategory) :
    subTensor hP K₁ M ⟶ subTensor hP K₂ M :=
  ObjectProperty.homMk (g.hom ▷ M.obj)

/-- The morphism `K ⊗ M₁ ⟶ K ⊗ M₂` for `M₁ ⟶ M₂`. -/
def subLeft (K : P.FullSubcategory) {M₁ M₂ : P.FullSubcategory} (g : M₁ ⟶ M₂) :
    subTensor hP K M₁ ⟶ subTensor hP K M₂ :=
  ObjectProperty.homMk (K.obj ◁ g.hom)

/-- The functor between full subcategories. -/
def subFunctor : P.FullSubcategory ⥤ Q.FullSubcategory :=
  Q.lift (P.ι ⋙ F) fun K ↦ hF K.obj K.property

/-- The morphism `F(K ⊗ M) ⟶ F(K) ⊗ F(M)` in the full subcategory. -/
def subMap (K M : P.FullSubcategory) : (subFunctor F hF).obj (subTensor hP K M) ⟶
    subTensor hQ ((subFunctor F hF).obj K) ((subFunctor F hF).obj M) :=
  ObjectProperty.homMk (μ K.obj M.obj)

/-- The compatibility with associators passes to full subcategories. -/
lemma subMap_associativity
    (h : ∀ K M N : C, F.map (α_ K M N).hom ≫ μ K (M ⊗ N) ≫ F.obj K ◁ μ M N =
      μ (K ⊗ M) N ≫ μ K M ▷ F.obj N ≫ (α_ (F.obj K) (F.obj M) (F.obj N)).hom)
    (K M N : P.FullSubcategory) :
    (subFunctor F hF).map (subAssoc hP K M N) ≫ subMap hP hQ F hF μ K (subTensor hP M N) ≫
        subLeft hQ _ (subMap hP hQ F hF μ M N) =
      subMap hP hQ F hF μ (subTensor hP K M) N ≫ subRight hQ (subMap hP hQ F hF μ K M) _ ≫
        subAssoc hQ _ _ _ :=
  ObjectProperty.hom_ext _ (h K.obj M.obj N.obj)

end FullSubcategory

/-- The isomorphism `f^*(K ⊗ M) ≅ f^*K ⊗ f^*M` as a morphism of complexes. -/
def pullbackTensorHom (K M : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ) :
    (pullbackComplex f).obj (K ⊗ M) ⟶ (pullbackComplex f).obj K ⊗ (pullbackComplex f).obj M :=
  (pullbackTensorTotalComplexIso f K M).hom

omit [HasSheafify X.J (Type u)] [HasSheafify Y.J (Type u)] in
/-- The morphisms `f^*(K ⊗ M) ⟶ f^*K ⊗ f^*M` are compatible with the associators. -/
lemma pullbackTensorHom_associativity
    (K M N : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ) :
    (pullbackComplex f).map (α_ K M N).hom ≫ pullbackTensorHom f K (M ⊗ N) ≫
        (pullbackComplex f).obj K ◁ pullbackTensorHom f M N =
      pullbackTensorHom f (K ⊗ M) N ≫ pullbackTensorHom f K M ▷ (pullbackComplex f).obj N ≫
        (α_ ((pullbackComplex f).obj K) ((pullbackComplex f).obj M)
          ((pullbackComplex f).obj N)).hom :=
  pullbackTensorTotalComplexIso_associativity f K M N

variable (Y) in
omit [Y.J.HasSheafCompose (forget RingCat.{u})] [Y.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [HasSheafify Y.J (Type u)] in
/-- A tensor product of K-flat complexes of flat modules is one. -/
lemma flatKFlatComplexes_tensor {K M : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ}
    (hK : flatKFlatComplexes Y K) (hM : flatKFlatComplexes Y M) : flatKFlatComplexes Y (K ⊗ M) :=
  ⟨DCAG.SheafOfModules.kFlat_tensorComplex Y.O hK.1 hM.1,
    isFlat_tensorComplex_X Y.O _ _ hK.2 hM.2⟩

/-- The pull-back of a K-flat complex of flat modules is one. -/
lemma flatKFlatComplexes_pullback (K : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ)
    (hK : flatKFlatComplexes Y K) : flatKFlatComplexes X ((pullbackComplex f).obj K) :=
  ⟨kFlat_pullbackComplex' f K hK.1 hK.2, isFlat_pullbackComplex_X f K hK.2⟩

variable (Y) in
/-- The tensor product of K-flat complexes of flat modules, in the general form. -/
abbrev modelTensor (K M : (flatKFlatComplexes Y).FullSubcategory) :
    (flatKFlatComplexes Y).FullSubcategory :=
  subTensor (P := flatKFlatComplexes Y) (flatKFlatComplexes_tensor Y) K M

/-- The functor `f^*` on K-flat complexes of flat modules, in the general form. -/
abbrev modelPullback :
    (flatKFlatComplexes Y).FullSubcategory ⥤ (flatKFlatComplexes X).FullSubcategory :=
  subFunctor (P := flatKFlatComplexes Y) (Q := flatKFlatComplexes X) (pullbackComplex f)
    (flatKFlatComplexes_pullback f)

/-- The morphism `f^*(K ⊗ M) ⟶ f^*K ⊗ f^*M` for K-flat complexes of flat modules. -/
abbrev modelMap (K M : (flatKFlatComplexes Y).FullSubcategory) :
    (modelPullback f).obj (modelTensor Y K M) ⟶
      modelTensor X ((modelPullback f).obj K) ((modelPullback f).obj M) :=
  subMap (P := flatKFlatComplexes Y) (Q := flatKFlatComplexes X) (flatKFlatComplexes_tensor Y)
    (flatKFlatComplexes_tensor X) (pullbackComplex f) (flatKFlatComplexes_pullback f)
    (pullbackTensorHom f) K M

end DCAG.Cohomology.DerivedPullbackOfToposHom

end
