/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/
DerivedPullbackTensorAssociativity.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/
DerivedPullbackTensorAssociativityModels.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackTensorBraiding.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; by a general lemma on tensor
products computed on models; docstrings.
-/
module

public import Preliminaries.Categories.Adjunction.PullbackInternalHomPushforward
public import Preliminaries.Categories.Localization.TensorOnModels
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorModels
public import Preliminaries.CohomologyOnSites.DerivedPullback.FlatTensorPullback
public import Preliminaries.CohomologyOnSites.DerivedPullback.PullbackTensorComplexCoherence
public import Preliminaries.CohomologyOnSites.DerivedTensor.Braiding

/-!
# Coherence of the derived pull-back of a tensor product

Let `f : X ⟶ Y` be a morphism of ringed topoi. The isomorphisms
`Lf^*(K ⊗^L L) ≅ Lf^*K ⊗^L Lf^*L` are compatible with the associativity and the symmetry of the
derived tensor products. For K-flat complexes of flat modules this is the statement on complexes,
and every object of `D(O_Y)` is the class of such a complex.

## Main results

* `DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackTensorIso_associativity`
* `DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackTensorIso_braiding`

## References

* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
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
  (TX : DCAG.SheafOfModules.DerivedTensorProduct.{c, u, u} X.toRingedSite)
  (TY : DCAG.SheafOfModules.DerivedTensorProduct.{c', u, u} Y.toRingedSite)

section Models

variable (Y) in
/-- The associator of K-flat complexes of flat modules. -/
private def flatAssoc (K M N : (flatKFlatComplexes Y).FullSubcategory) :
    flatTensor Y (flatTensor Y K M) N ⟶ flatTensor Y K (flatTensor Y M N) :=
  ObjectProperty.homMk (α_ K.obj M.obj N.obj).hom

variable (Y) in
/-- The morphism `K₁ ⊗ M ⟶ K₂ ⊗ M` for `K₁ ⟶ K₂`. -/
private def flatRight {K₁ K₂ : (flatKFlatComplexes Y).FullSubcategory} (g : K₁ ⟶ K₂)
    (M : (flatKFlatComplexes Y).FullSubcategory) : flatTensor Y K₁ M ⟶ flatTensor Y K₂ M :=
  ObjectProperty.homMk (g.hom ▷ M.obj)

variable (Y) in
/-- The morphism `K ⊗ M₁ ⟶ K ⊗ M₂` for `M₁ ⟶ M₂`. -/
private def flatLeft (K : (flatKFlatComplexes Y).FullSubcategory)
    {M₁ M₂ : (flatKFlatComplexes Y).FullSubcategory} (g : M₁ ⟶ M₂) :
    flatTensor Y K M₁ ⟶ flatTensor Y K M₂ :=
  ObjectProperty.homMk (K.obj ◁ g.hom)

private lemma flatPullbackTensor_assoc_left (K M N : (flatKFlatComplexes Y).FullSubcategory) :
    (flatPullback f).map (flatAssoc Y K M N) ≫ flatPullbackTensor f K (flatTensor Y M N) ≫
        flatLeft X _ (flatPullbackTensor f M N) =
      (modelPullback f).map
          (subAssoc (P := flatKFlatComplexes Y) (flatKFlatComplexes_tensor Y) K M N) ≫
        modelMap f K (modelTensor Y M N) ≫
          subLeft (P := flatKFlatComplexes X) (flatKFlatComplexes_tensor X)
            ((modelPullback f).obj K) (modelMap f M N) :=
  rfl

private lemma flatPullbackTensor_assoc_right (K M N : (flatKFlatComplexes Y).FullSubcategory) :
    flatPullbackTensor f (flatTensor Y K M) N ≫ flatRight X (flatPullbackTensor f K M) _ ≫
        flatAssoc X _ _ _ =
      modelMap f (modelTensor Y K M) N ≫
        subRight (P := flatKFlatComplexes X) (flatKFlatComplexes_tensor X) (modelMap f K M)
            ((modelPullback f).obj N) ≫
          subAssoc (P := flatKFlatComplexes X) (flatKFlatComplexes_tensor X)
            ((modelPullback f).obj K) ((modelPullback f).obj M) ((modelPullback f).obj N) :=
  rfl

private theorem flatPullbackTensor_assoc (K M N : (flatKFlatComplexes Y).FullSubcategory) :
    (flatPullback f).map (flatAssoc Y K M N) ≫ flatPullbackTensor f K (flatTensor Y M N) ≫
        flatLeft X _ (flatPullbackTensor f M N) =
      flatPullbackTensor f (flatTensor Y K M) N ≫ flatRight X (flatPullbackTensor f K M) _ ≫
        flatAssoc X _ _ _ :=
  (flatPullbackTensor_assoc_left f K M N).trans
    ((subMap_associativity (P := flatKFlatComplexes Y) (Q := flatKFlatComplexes X)
      (flatKFlatComplexes_tensor Y) (flatKFlatComplexes_tensor X) (pullbackComplex f)
      (flatKFlatComplexes_pullback f) (pullbackTensorHom f) (pullbackTensorHom_associativity f)
      K M N).trans (flatPullbackTensor_assoc_right f K M N).symm)

omit [Y.J.HasSheafCompose (forget RingCat.{u})] [Y.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [HasSheafify Y.J (Type u)] in
private theorem flatTensorQIso_assoc (K M N : (flatKFlatComplexes Y).FullSubcategory) :
    (TY.tensor.map (flatTensorQIso TY K M).hom).app ((flatQ Y).obj N) ≫
        (flatTensorQIso TY (flatTensor Y K M) N).hom ≫ (flatQ Y).map (flatAssoc Y K M N) =
      (TY.associatorGeneral _ _ _).hom ≫
        (TY.tensor.obj ((flatQ Y).obj K)).map (flatTensorQIso TY M N).hom ≫
          (flatTensorQIso TY K (flatTensor Y M N)).hom :=
  TY.comparison_associator K.2.1 M.2.1 N.2.1

omit [Y.J.HasSheafCompose (forget RingCat.{u})] [Y.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [HasSheafify Y.J (Type u)] in
private theorem flatTensorQIso_right {K₁ K₂ : (flatKFlatComplexes Y).FullSubcategory}
    (g : K₁ ⟶ K₂) (M : (flatKFlatComplexes Y).FullSubcategory) :
    (TY.tensor.map ((flatQ Y).map g)).app ((flatQ Y).obj M) ≫ (flatTensorQIso TY K₂ M).hom =
      (flatTensorQIso TY K₁ M).hom ≫ (flatQ Y).map (flatRight Y g M) := by
  have h := TY.comparison_naturality g.hom (𝟙 M.obj) K₁.2.1 K₂.2.1 M.2.1 M.2.1
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h

omit [Y.J.HasSheafCompose (forget RingCat.{u})] [Y.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [HasSheafify Y.J (Type u)] in
private theorem flatTensorQIso_left (K : (flatKFlatComplexes Y).FullSubcategory)
    {M₁ M₂ : (flatKFlatComplexes Y).FullSubcategory} (g : M₁ ⟶ M₂) :
    (TY.tensor.obj ((flatQ Y).obj K)).map ((flatQ Y).map g) ≫ (flatTensorQIso TY K M₂).hom =
      (flatTensorQIso TY K M₁).hom ≫ (flatQ Y).map (flatLeft Y K g) := by
  have h := TY.comparison_naturality (𝟙 K.obj) g.hom K.2.1 K.2.1 M₁.2.1 M₂.2.1
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp] at h
  exact h

omit [Y.J.HasSheafCompose (forget RingCat.{u})] [Y.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [HasSheafify Y.J (Type u)] [Y.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
private theorem associatorGeneral_naturality'
    {x₁ x₂ y₁ y₂ z₁ z₂ : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))}
    (a : x₁ ⟶ x₂) (b : y₁ ⟶ y₂) (e : z₁ ⟶ z₂) :
    (TY.tensor.map ((TY.tensor.map a).app y₁)).app z₁ ≫
        (TY.tensor.map ((TY.tensor.obj x₂).map b)).app z₁ ≫
          (TY.tensor.obj ((TY.tensor.obj x₂).obj y₂)).map e ≫ (TY.associatorGeneral x₂ y₂ z₂).hom =
      (TY.associatorGeneral x₁ y₁ z₁).hom ≫ (TY.tensor.map a).app _ ≫
        (TY.tensor.obj x₂).map ((TY.tensor.map b).app z₁) ≫
          (TY.tensor.obj x₂).map ((TY.tensor.obj y₂).map e) := by
  simpa only [Functor.map_comp, NatTrans.comp_app, Category.assoc] using
    TY.associatorGeneral_naturality a b e

/-- The compatibility with associators for K-flat complexes of flat modules. -/
private theorem associativity_flatQ (K M N : (flatKFlatComplexes Y).FullSubcategory) :
    (derivedPullback f).map (TY.associatorGeneral ((flatQ Y).obj K) ((flatQ Y).obj M)
          ((flatQ Y).obj N)).hom ≫
        derivedPullbackTensorHom f TX TY _ _ ≫
          (TX.tensor.obj _).map (derivedPullbackTensorHom f TX TY _ _) =
      derivedPullbackTensorHom f TX TY _ _ ≫
        (TX.tensor.map (derivedPullbackTensorHom f TX TY _ _)).app _ ≫
          (TX.associatorGeneral _ _ _).hom :=
  TensorOnModels.associativity (t := flatTensor Y) (t' := flatTensor X) TY.tensor TX.tensor
    (derivedPullback f) (derivedPullbackTensorHom f TX TY)
    (derivedPullbackTensorHom_naturality_left f TX TY)
    (derivedPullbackTensorHom_naturality_right f TX TY) (flatQ Y) (flatQ X) (flatPullback f)
    (flatPullbackQIso f) (flatPullbackQIso_naturality f) (flatTensorQIso TY) (flatTensorQIso TX)
    (flatPullbackTensor f) (derivedPullbackTensorHom_flatQ f TX TY)
    (fun A B E ↦ (TY.associatorGeneral A B E).hom) (fun A B E ↦ (TX.associatorGeneral A B E).hom)
    (associatorGeneral_naturality' TX) (flatAssoc Y) (flatAssoc X) (flatTensorQIso_assoc TY)
    (flatTensorQIso_assoc TX) (flatRight X) (flatLeft X) (flatTensorQIso_right TX)
    (flatTensorQIso_left TX) (flatPullbackTensor_assoc f) K M N

end Models

/-- The isomorphisms `Lf^*(A ⊗^L B) ≅ Lf^*A ⊗^L Lf^*B` are compatible with the associators. -/
theorem derivedPullbackTensorIso_associativity
    (A B E : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))) :
    (derivedPullback f).map (TY.associatorGeneral A B E).hom ≫
        (derivedPullbackTensorIso f TX TY).hom.app (A, (TY.tensor.obj B).obj E) ≫
        (TX.tensor.obj ((derivedPullback f).obj A)).map
          ((derivedPullbackTensorIso f TX TY).hom.app (B, E)) =
      (derivedPullbackTensorIso f TX TY).hom.app ((TY.tensor.obj A).obj B, E) ≫
        (TX.tensor.map ((derivedPullbackTensorIso f TX TY).hom.app (A, B))).app
          ((derivedPullback f).obj E) ≫
        (TX.associatorGeneral ((derivedPullback f).obj A) ((derivedPullback f).obj B)
          ((derivedPullback f).obj E)).hom :=
  PullbackInternalHom.assoc_of_iso TY.tensor TX.tensor (derivedPullbackTensorIso f TX TY)
    TY.associatorGeneral TX.associatorGeneral
    (fun a b e ↦ TY.associatorGeneral_naturality a b e)
    (fun a b e ↦ TX.associatorGeneral_naturality a b e) ((flatQ Y).objObjPreimageIso A).symm
    ((flatQ Y).objObjPreimageIso B).symm ((flatQ Y).objObjPreimageIso E).symm
    (associativity_flatQ f TX TY _ _ _)

/-- The isomorphisms `Lf^*(A ⊗^L B) ≅ Lf^*A ⊗^L Lf^*B` are compatible with the symmetries. -/
theorem derivedPullbackTensorIso_braiding
    (A B : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O))) :
    (derivedPullback f).map (TY.braiding A B).hom ≫
        (derivedPullbackTensorIso f TX TY).hom.app (B, A) =
      (derivedPullbackTensorIso f TX TY).hom.app (A, B) ≫
        (TX.braiding ((derivedPullback f).obj A) ((derivedPullback f).obj B)).hom :=
  TensorOnModels.braiding_of_iso TY.tensor TX.tensor (derivedPullback f)
    (derivedPullbackTensorHom f TX TY) (derivedPullbackTensorHom_naturality_left f TX TY)
    (derivedPullbackTensorHom_naturality_right f TX TY) (fun A B ↦ (TY.braiding A B).hom)
    (fun A B ↦ (TX.braiding A B).hom) (fun a b ↦ TY.braiding_hom_naturality a b)
    (fun a b ↦ TX.braiding_hom_naturality a b) ((flatQ Y).objObjPreimageIso A)
    ((flatQ Y).objObjPreimageIso B)
    (TensorOnModels.braiding TY.tensor TX.tensor (derivedPullback f)
      (derivedPullbackTensorHom f TX TY) (flatQ Y) (flatQ X) (flatPullback f)
      (flatPullbackQIso f) (flatPullbackQIso_naturality f) (flatTensorQIso TY) (flatTensorQIso TX)
      (flatPullbackTensor f) (derivedPullbackTensorHom_flatQ f TX TY)
      (fun A B ↦ (TY.braiding A B).hom) (fun A B ↦ (TX.braiding A B).hom)
      (fun a b ↦ TX.braiding_hom_naturality a b)
      (fun K M ↦ ObjectProperty.homMk (β_ K.obj M.obj).hom)
      (fun K M ↦ ObjectProperty.homMk (β_ K.obj M.obj).hom)
      (fun K M ↦ TY.comparison_braiding K.obj M.obj K.2.1 M.2.1)
      (fun K M ↦ TX.comparison_braiding K.obj M.obj K.2.1 M.2.1)
      (fun K M ↦ ObjectProperty.hom_ext _
        (pullbackTensorTotalComplexIso_braiding f K.obj M.obj)) _ _)

end DCAG.Cohomology.DerivedPullbackOfToposHom

end
