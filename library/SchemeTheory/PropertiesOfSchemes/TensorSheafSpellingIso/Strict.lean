/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TensorSheafSpellingIso/Strict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparisonComp
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparisonId
public import Preliminaries.ModulesOnSites.Sheaf.TensorConstructionsAgree
public import Preliminaries.SheavesOfModules.SectionProduct.MonoidalRightUnitorCompare
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartPullbackCotensorator
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjSectionsUniqueness

/-!
# Pullback of tensor products and the left unitor

The modules on a scheme have two tensor products: that of
`DCAG.SheafInternalHom.schemeMonoidalCategory` and the tensor product sheaf `tensorModules`, which
is the tensor product of `DCAG.PullbackGradedAlgebra.monoidalCategory`. They are isomorphic by
`tensorIsoTensorModules`.

## Main definitions

* `DCAG.TensorSheafSpellingIso.pullbackCompIso`: the isomorphism `f^* g^* ≅ (f ≫ g)^*`.
* `DCAG.TensorSheafSpellingIso.tensorModulesAssociator`,
  `DCAG.TensorSheafSpellingIso.tensorModulesLeftUnitor`: the associator and the left unitor of the
  tensor product sheaf.

## Main results

* `DCAG.TensorSheafSpellingIso.tensorIsoTensorModules_naturality`: the isomorphism of the two tensor
  products is natural.
* `DCAG.TensorSheafSpellingIso.isIso_pullbackCotensorator`: the morphism
  `j^* (A ⊗ B) ⟶ j^* A ⊗ j^* B` is an isomorphism.
* `DCAG.TensorSheafSpellingIso.pullbackCotensorator_leftUnitor`: it is compatible with the left
  unitors.

## Implementation notes

`rw` does not see that a goal with both unit objects or both sheaves of rings is type-correct; such
steps are terms.

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace AlgebraicGeometry
open RingedSpaceModuleAdjunction DCAG.RingedSpace

universe u

namespace DCAG.TensorSheafSpellingIso

section Strict

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

variable (Z : RingedSpace.{u, u})

/-- The morphism of tensor product sheaves given by two morphisms is their tensor product in
`DCAG.PullbackGradedAlgebra.monoidalCategory`. -/
theorem tensorSheafMap_eq_tensorHom
    {A A' B B' : SheafOfModules.{u} (structureRingSheaf Z)} (f : A ⟶ A') (g : B ⟶ B') :
    (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨Z.presheaf, Z.IsSheaf⟩)).map (X := (A, B)) (Y := (A', B')) (f, g)
      = f ⊗ₘ g :=
  (DCAG.TensorSheafDedup.tensorSheafMap_eq_sheafifyMap Z f g).trans
    (DCAG.SheafOfModules.tensorHom_eq_sheafify_map Z.presheaf
      (structureSheafRing Z).property f g).symm

/-- The morphism of tensor product sheaves given by a morphism `f` in the first factor is the
whiskering `f ▷ B`. -/
theorem tensorSheafMap_id_right_eq_whiskerRight
    {A A' : SheafOfModules.{u} (structureRingSheaf Z)} (f : A ⟶ A')
    (B : SheafOfModules.{u} (structureRingSheaf Z)) :
    (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨Z.presheaf, Z.IsSheaf⟩)).map (X := (A, B)) (Y := (A', B)) (f, 𝟙 B)
      = f ▷ B :=
  (tensorSheafMap_eq_tensorHom Z f (𝟙 B)).trans (MonoidalCategory.tensorHom_id f B)

end Strict

section Scheme

open DCAG.AmplePullbackPart1 (tensorIsoTensorModules)
open DCAG.RelativeVeryAmple (tensorModules)
open DCAG.SectionRingGeometric (unitComparison unitModule)
open DCAG.AlgebraicGeometry.ProjChartPullbackCotensorator
  (tensorModulesMap pullbackTensorModules pullbackCotensorator pullbackCotensorator_eq
    pullbackTensorModules_naturality)

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

variable (Y : Scheme.{u})

/-- The isomorphism `tensorIsoTensorModules` is `DCAG.SheafOfModules.tensorObjIso`. -/
theorem tensorIsoTensorModules_eq (A B : Y.Modules) :
    tensorIsoTensorModules Y A B
      = DCAG.SheafOfModules.tensorObjIso Y.presheaf
          (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf Y) A B :=
  DCAG.SheafOfModules.Invertible.tensorIso_eq_tensorObjIso Y.presheaf
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf Y) A B

/-- The isomorphism between the two tensor products is natural. -/
theorem tensorIsoTensorModules_naturality {A A' B B' : Y.Modules} (f : A ⟶ A') (g : B ⟶ B') :
    (f ⊗ₘ g) ≫ (tensorIsoTensorModules Y A' B').hom
      = (tensorIsoTensorModules Y A B).hom ≫ tensorModulesMap Y f g := by
  rw [tensorIsoTensorModules_eq, tensorIsoTensorModules_eq]
  exact monoidalTensorIso_naturality Y f g

variable {Y' : Scheme.{u}} (j : Y' ⟶ Y)

/-- The morphism `j^* (A ⊗ B) ⟶ j^* A ⊗ j^* B` is an isomorphism. -/
@[ega "0 4.3.3" "special case"]
instance isIso_pullbackCotensorator (A B : Y.Modules) :
    IsIso (pullbackCotensorator j A B) := by
  rw [pullbackCotensorator_eq]
  infer_instance

/-- The morphism `j^* (A ⊗ B) ⟶ j^* A ⊗ j^* B` corresponds to the isomorphism
`pullbackTensorModules` under the isomorphisms between the two tensor products. -/
theorem pullbackCotensorator_comp_tensorIso (A B : Y.Modules) :
    pullbackCotensorator j A B ≫
        (tensorIsoTensorModules Y' ((Scheme.Modules.pullback j).obj A)
          ((Scheme.Modules.pullback j).obj B)).hom
      = (Scheme.Modules.pullback j).map (tensorIsoTensorModules Y A B).hom ≫
        (pullbackTensorModules j A B).hom := by
  rw [pullbackCotensorator_eq, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The morphism `j^* 𝟙_ ⟶ 𝟙_` corresponds to `j^* 𝒪_Y ⟶ 𝒪_{Y'}` under the isomorphisms between the
monoidal unit and the structure sheaf. -/
theorem unitPullbackHom_eq_pullbackUnitComparison :
    DCAG.PullbackUnitSection.unitPullbackHom j =
      (Scheme.Modules.pullback j).map (unitComparison Y).hom ≫
        DCAG.PullbackTensorCoherence.pullbackUnitComparison j.toLRSHom.toShHom ≫
          (unitComparison Y').inv :=
  rfl

section CompLaw

variable {W W' W'' : Scheme.{u}} (f : W ⟶ W') (g : W' ⟶ W'')

/-- The isomorphism `f^* g^* ≅ (f ≫ g)^*`. -/
def pullbackCompIso :
    Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f
      ≅ Scheme.Modules.pullback (f ≫ g) :=
  DCAG.PullbackTensorCoherence.pullbackCompIso
    (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom f))
    (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom g))

end CompLaw

section AssocLaw

/-- The associator of the tensor product sheaf. -/
def tensorModulesAssociator (Z : Scheme.{u}) (A B C : Z.Modules) :
    tensorModules Z (tensorModules Z A B) C ≅ tensorModules Z A (tensorModules Z B C) :=
  @MonoidalCategoryStruct.associator _ _
    (DCAG.PullbackGradedAlgebra.monoidalCategory Z.toRingedSpace).toMonoidalCategoryStruct
    A B C

end AssocLaw

section UnitorLaws

/-- An isomorphism at the end of a composite cancels with its inverse. -/
private theorem comp_comp_inv_comp {C : Type*} [Category C] {A B D E : C} (a : A ⟶ B) (b : B ⟶ D)
    (i : D ⟶ E) (i' : E ⟶ D) (h : i ≫ i' = 𝟙 D) : (a ≫ b ≫ i) ≫ i' = a ≫ b := by
  rw [Category.assoc, Category.assoc, h, Category.comp_id]

/-- Whiskerings of two pairs of morphisms with the same composite have the same composite. -/
private theorem whiskerRight_comp_cancel₂ {D : Type*} [Category D] [MonoidalCategory D]
    {U₀ U₁ U₂ U₃ V R : D} (a : U₀ ⟶ U₁) (b : U₁ ⟶ U₂) (c : U₀ ⟶ U₃) (d : U₃ ⟶ U₂)
    (h : a ≫ b = c ≫ d) (t : U₂ ⊗ V ⟶ R) :
    a ▷ V ≫ b ▷ V ≫ t = c ▷ V ≫ d ▷ V ≫ t := by
  rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, h,
    MonoidalCategory.comp_whiskerRight, Category.assoc]

/-- The first two factors of a composite may be replaced by two factors with the same composite. -/
private theorem comp_comp_of_eq {C : Type*} [Category C] {A B B' D E : C} (x : A ⟶ B) (y : B ⟶ D)
    (z : A ⟶ B') (w : B' ⟶ D) (h : x ≫ y = z ≫ w) (r : D ⟶ E) : z ≫ w ≫ r = x ≫ y ≫ r := by
  rw [← Category.assoc, ← h, Category.assoc]

/-- The left unitor of the tensor product sheaf, whose unit is the structure sheaf. -/
def tensorModulesLeftUnitor (Z : Scheme.{u}) (A : Z.Modules) :
    tensorModules Z (unitModule Z) A ≅ A :=
  @MonoidalCategoryStruct.leftUnitor _ _
    (DCAG.PullbackGradedAlgebra.monoidalCategory Z.toRingedSpace).toMonoidalCategoryStruct A

/-- The left unitor of `DCAG.SheafOfModules.monoidalCategory` is that of the tensor product sheaf
after `tensorIsoTensorModules`. -/
private theorem leftUnitor_two_hom_eq (Z : Scheme.{u}) (A : Z.Modules) :
    (@MonoidalCategoryStruct.leftUnitor _ _
        (DCAG.SheafOfModules.monoidalCategory Z.presheaf
          (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf Z)).toMonoidalCategoryStruct
        A).hom
      = (tensorIsoTensorModules Z (unitModule Z) A).hom ≫ (tensorModulesLeftUnitor Z A).hom :=
  (DCAG.SheafOfModules.leftUnitor_hom_eq Z.presheaf
      (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf Z) A).trans
    (congrArg₂ (· ≫ ·) (congrArg Iso.hom (tensorIsoTensorModules_eq Z (unitModule Z) A)).symm
      (congrArg Iso.hom (DCAG.SheafOfModules.leftUnitor_eq_tensorSheafLeftUnitor Z.presheaf
        (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf Z) A)).symm)

/-- The left unitors of `DCAG.SheafOfModules.monoidalCategory` and of `schemeMonoidalCategory`
differ by the isomorphism between their units. -/
private theorem leftUnitor_monoidalCategory_hom (Z : Scheme.{u}) (A : Z.Modules) :
    (@MonoidalCategoryStruct.leftUnitor _ _
        (DCAG.SheafOfModules.monoidalCategory Z.presheaf
          (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf Z)).toMonoidalCategoryStruct
        A).hom
      = (unitComparison Z).inv ▷ A ≫ (λ_ A).hom :=
  AlgebraicGeometry.leftUnitor_sheafOfModulesMonoidal_hom Z.presheaf
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf Z) A

/-- The left unitors of the two tensor products correspond under the isomorphisms between the tensor
products and between the units. -/
theorem leftUnitor_hom_tensorIsoTensorModules (Z : Scheme.{u}) (A : Z.Modules) :
    (unitComparison Z).inv ▷ A ≫ (λ_ A).hom
      = (tensorIsoTensorModules Z (unitModule Z) A).hom ≫ (tensorModulesLeftUnitor Z A).hom :=
  (leftUnitor_monoidalCategory_hom Z A).symm.trans (leftUnitor_two_hom_eq Z A)

/-- The left unitor in terms of that of the tensor product sheaf. -/
theorem leftUnitor_hom_eq_tensorModulesLeftUnitor (Z : Scheme.{u}) (A : Z.Modules) :
    (λ_ A).hom = (unitComparison Z).hom ▷ A ≫
      (tensorIsoTensorModules Z (unitModule Z) A).hom ≫ (tensorModulesLeftUnitor Z A).hom := by
  rw [← leftUnitor_hom_tensorIsoTensorModules, ← Category.assoc,
    ← MonoidalCategory.comp_whiskerRight, Iso.hom_inv_id, MonoidalCategory.id_whiskerRight,
    Category.id_comp]

/-- The morphism `j^* 𝒪_Y ⟶ 𝒪_{Y'}`. -/
def unitComparisonPullback :
    (Scheme.Modules.pullback j).obj (unitModule Y) ⟶ unitModule Y' :=
  DCAG.PullbackTensorCoherence.pullbackUnitComparison
    (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom j))

/-- The isomorphism `pullbackTensorModules` is compatible with the left unitors of the tensor
product sheaf. -/
theorem pullbackTensorModules_leftUnitor (A : Y.Modules) :
    (Scheme.Modules.pullback j).map (tensorModulesLeftUnitor Y A).hom
      = (pullbackTensorModules j (unitModule Y) A).hom ≫
        tensorModulesMap Y' (unitComparisonPullback Y j)
            (𝟙 ((Scheme.Modules.pullback j).obj A)) ≫
          (tensorModulesLeftUnitor Y' ((Scheme.Modules.pullback j).obj A)).hom :=
  (DCAG.PullbackTensorCoherence.pullbackTensorComparison_leftUnitor
      (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom j)) A).trans
    (congrArg (fun z ↦ (pullbackTensorModules j (unitModule Y) A).hom ≫ z ≫
        (tensorModulesLeftUnitor Y' ((Scheme.Modules.pullback j).obj A)).hom)
      (tensorSheafMap_id_right_eq_whiskerRight Y'.toRingedSpace
        (DCAG.PullbackTensorCoherence.pullbackUnitComparison
          (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom j)))
        ((Scheme.Modules.pullback j).obj A)).symm)

/-- The morphisms `j^* 𝟙_ ⟶ 𝟙_` and `j^* 𝒪_Y ⟶ 𝒪_{Y'}` commute with the isomorphisms from the
monoidal unit to the structure sheaf. -/
theorem unitPullbackHom_comp_unitComparison :
    DCAG.PullbackUnitSection.unitPullbackHom j ≫ (unitComparison Y').hom
      = (Scheme.Modules.pullback j).map (unitComparison Y).hom ≫ unitComparisonPullback Y j :=
  (congrArg (fun z ↦ z ≫ (unitComparison Y').hom)
      (unitPullbackHom_eq_pullbackUnitComparison Y j)).trans
    (comp_comp_inv_comp _ _ _ _ (unitComparison Y').inv_hom_id)

/-- The pullback of the left unitor in terms of the left unitor of the tensor product sheaf. -/
private theorem leftUnitor_aux_left (A : Y.Modules) :
    (Scheme.Modules.pullback j).map (λ_ A).hom
      = (Scheme.Modules.pullback j).map ((unitComparison Y).hom ▷ A) ≫
        (Scheme.Modules.pullback j).map (tensorIsoTensorModules Y (unitModule Y) A).hom ≫
          (pullbackTensorModules j (unitModule Y) A).hom ≫
            tensorModulesMap Y' (unitComparisonPullback Y j)
                (𝟙 ((Scheme.Modules.pullback j).obj A)) ≫
              (tensorModulesLeftUnitor Y' ((Scheme.Modules.pullback j).obj A)).hom := by
  rw [leftUnitor_hom_eq_tensorModulesLeftUnitor Y A, Functor.map_comp, Functor.map_comp,
    pullbackTensorModules_leftUnitor]

/-- The morphism `j^* (𝒪_Y ⊗ A) ⟶ j^* 𝒪_Y ⊗ j^* A`, followed by `j^* 𝒪_Y ⟶ 𝒪_{Y'}` and
`tensorIsoTensorModules`, in terms of `pullbackTensorModules`. -/
private theorem leftUnitor_aux_mid (A : Y.Modules) :
    pullbackCotensorator j (unitModule Y) A ≫
        (unitComparisonPullback Y j ▷ (Scheme.Modules.pullback j).obj A) ≫
          (tensorIsoTensorModules Y' (unitModule Y') ((Scheme.Modules.pullback j).obj A)).hom
      = (Scheme.Modules.pullback j).map (tensorIsoTensorModules Y (unitModule Y) A).hom ≫
        (pullbackTensorModules j (unitModule Y) A).hom ≫
          tensorModulesMap Y' (unitComparisonPullback Y j)
              (𝟙 ((Scheme.Modules.pullback j).obj A)) := by
  rw [← MonoidalCategory.tensorHom_id, tensorIsoTensorModules_naturality,
    reassoc_of% (pullbackCotensorator_comp_tensorIso Y j (unitModule Y) A)]

/-- The morphism `j^* (𝟙_ ⊗ A) ⟶ j^* 𝟙_ ⊗ j^* A`, followed by `j^* 𝟙_ ⟶ 𝟙_` and the
left unitor, in terms of the left unitor of the tensor product sheaf. -/
private theorem leftUnitor_aux_right (A : Y.Modules) :
    pullbackCotensorator j (𝟙_ Y.Modules) A ≫
        (DCAG.PullbackUnitSection.unitPullbackHom j ▷ (Scheme.Modules.pullback j).obj A) ≫
          (λ_ ((Scheme.Modules.pullback j).obj A)).hom
      = (Scheme.Modules.pullback j).map ((unitComparison Y).hom ▷ A) ≫
        (Scheme.Modules.pullback j).map (tensorIsoTensorModules Y (unitModule Y) A).hom ≫
          (pullbackTensorModules j (unitModule Y) A).hom ≫
            tensorModulesMap Y' (unitComparisonPullback Y j)
                (𝟙 ((Scheme.Modules.pullback j).obj A)) ≫
              (tensorModulesLeftUnitor Y' ((Scheme.Modules.pullback j).obj A)).hom :=
  (congrArg (fun z ↦ pullbackCotensorator j (𝟙_ Y.Modules) A ≫
        (DCAG.PullbackUnitSection.unitPullbackHom j ▷ (Scheme.Modules.pullback j).obj A) ≫ z)
      (leftUnitor_hom_eq_tensorModulesLeftUnitor Y'
        ((Scheme.Modules.pullback j).obj A))).trans
    ((congrArg (fun z ↦ pullbackCotensorator j (𝟙_ Y.Modules) A ≫ z)
        (whiskerRight_comp_cancel₂ _ _ _ _ (unitPullbackHom_comp_unitComparison Y j) _)).trans
      ((comp_comp_of_eq _ _ _ _
          (DCAG.AlgebraicGeometry.ProjChartPullbackCotensorator.pullbackCotensorator_whiskerRight
            j (unitComparison Y).hom A) _).trans
        (congrArg (fun z ↦ (Scheme.Modules.pullback j).map ((unitComparison Y).hom ▷ A) ≫ z)
          ((DCAG.SheafOfModules.comp_assoc₃ _ _ _ _).symm.trans
            ((congrArg (fun z ↦ z ≫
                  (tensorModulesLeftUnitor Y' ((Scheme.Modules.pullback j).obj A)).hom)
                (leftUnitor_aux_mid Y j A)).trans
              (DCAG.SheafOfModules.comp_assoc₃ _ _ _ _))))))

/-- The morphism `j^* (𝟙_ ⊗ A) ⟶ j^* 𝟙_ ⊗ j^* A`, followed by `j^* 𝟙_ ⟶ 𝟙_` and the left unitor, is
the pullback of the left unitor. -/
theorem pullbackCotensorator_leftUnitor (A : Y.Modules) :
    (Scheme.Modules.pullback j).map (λ_ A).hom
      = pullbackCotensorator j (𝟙_ Y.Modules) A ≫
        (DCAG.PullbackUnitSection.unitPullbackHom j ▷ (Scheme.Modules.pullback j).obj A) ≫
          (λ_ ((Scheme.Modules.pullback j).obj A)).hom :=
  (leftUnitor_aux_left Y j A).trans (leftUnitor_aux_right Y j A).symm

end UnitorLaws

end Scheme

end DCAG.TensorSheafSpellingIso
