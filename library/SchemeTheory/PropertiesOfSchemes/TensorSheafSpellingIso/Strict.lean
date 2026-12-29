/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TensorSheafSpellingIso/Strict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparisonComp
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparisonId
public import Preliminaries.ModulesOnSites.Sheaf.TensorConstructionsAgree
public import Preliminaries.SheavesOfModules.SectionProduct.MonoidalRightUnitorCompare
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartPullbackCotensorator
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.PullbackUnitSection
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The functoriality of the tensor product sheaf is the tensor product of morphisms

Three monoidal structures on the sheaves of modules over a ringed space `Z` occur in this
development, and they are not definitionally equal. Two of them localize the objectwise monoidal
structure on presheaves of modules along sheafification —
`DCAG.SheafInternalHom.monoidalCategory`, whose unit is the sheafification of the presheaf unit,
and `DCAG.SheafOfModules.monoidalCategory`, whose unit is `SheafOfModules.unit` — and the third,
`DCAG.PullbackGradedAlgebra.monoidalCategory`, is the first of those conjugated so that its
tensor product is the tensor product sheaf of [Stacks, Tag 01CA] and its unit is
`SheafOfModules.unit`, both on the nose. The coherences of [Stacks, Tag 01CD] are stated in the
third.

The objects of the first and the third are compared by
`DCAG.AmplePullbackPart1.tensorIsoTensorModules`, naturally against [Stacks, Tag 01CB]'s
functorial action `DCAG.SheafOfModules.TensorStalkRingedSpace.tensorSheafMap`. This file proves
that `tensorSheafMap` is the tensor product of morphisms of the third structure, so that a
statement proved in one of the two structures transfers to the other by conjugation, and carries
out that transfer for the compatibility of the identity law `(𝟙 Y)^* ≅ 𝟭`, the composition law
`f^* g^* ≅ (f ≫ g)^*`, the associator and the unitors with the cotensorator of
`DCAG.AlgebraicGeometry.ProjChartPullbackCotensorator.pullbackCotensorator` and the
structure-sheaf comparison `DCAG.PullbackUnitSection.unitPullbackHom`.

## Main results

* `DCAG.TensorSheafSpellingIso.tensorSheafMap_eq_tensorHom`, with
  `tensorSheafMap_id_right_eq_whiskerRight` and `tensorSheafMap_id_left_eq_whiskerLeft`: the
  functorial action of the tensor product sheaf of [Stacks, Tag 01CB] is the tensor product of
  morphisms, and its two whiskerings, of the monoidal structure of
  `DCAG.PullbackGradedAlgebra.monoidalCategory`.
* `DCAG.TensorSheafSpellingIso.unitPullbackHom_eq_pullbackUnitComparison`: the structure-sheaf
  comparison of [Stacks, Tag 01CD] read at the monoidal unit of
  `DCAG.SheafInternalHom.schemeMonoidalCategory` is
  `DCAG.PullbackTensorCoherence.pullbackUnitComparison`, conjugated by the comparison of the two
  unit objects.
* `DCAG.TensorSheafSpellingIso.tensorIsoTensorModules_naturality` and
  `tensorIsoTensorModules_inv_naturality`: naturality of the comparison of the two tensor products,
  in both directions.
* `DCAG.TensorSheafSpellingIso.isIso_pullbackCotensorator` and `pullbackCotensoratorIso`: the
  cotensorator of an inverse image is invertible, i.e. `j^*(A ⊗ B) ≅ j^*A ⊗ j^*B` for the monoidal
  structure the tensor powers are read in, for an arbitrary morphism of schemes `j`.
* `DCAG.TensorSheafSpellingIso.pullbackCotensorator_comp_tensorIso`: the cotensorator against the
  comparison of the two tensor products is the comparison of [Stacks, Tag 01CD].
* `DCAG.TensorSheafSpellingIso.tensorModulesAssociator` and `tensorModulesAssociator_hom_eq`: the
  associativity constraint of the tensor product sheaf, at the scheme spelling, and the
  identification of it with the monoidal associator conjugated by the comparison of the two tensor
  products.
* `DCAG.TensorSheafSpellingIso.tensorModulesLeftUnitor` and `tensorModulesRightUnitor`: the two
  unit constraints of the tensor product sheaf, at the scheme spelling, with
  `leftUnitor_hom_tensorIsoTensorModules` and `rightUnitor_hom_tensorIsoTensorModules` identifying
  them with the monoidal unitors conjugated by the comparison of the two tensor products and of the
  two unit objects, and `leftUnitor_hom_eq_tensorModulesLeftUnitor` and
  `rightUnitor_hom_eq_tensorModulesRightUnitor` those identifications written without inverses.
* `DCAG.TensorSheafSpellingIso.unitComparisonPullback`: the structure-sheaf comparison of
  [Stacks, Tag 01CD] at the scheme spellings, and `unitPullbackHom_comp_unitComparison`, which is
  `unitPullbackHom_eq_pullbackUnitComparison` rearranged so that the two unit comparisons meet.
* `DCAG.TensorSheafSpellingIso.pullbackTensorModules_leftUnitor` and
  `pullbackTensorModules_rightUnitor`: the comparison of [Stacks, Tag 01CD] is compatible with the
  two unit constraints of the tensor product sheaf, in the `tensorModules` spelling.
* `DCAG.TensorSheafSpellingIso.pullbackCotensorator_leftUnitor` and
  `pullbackCotensorator_rightUnitor`: the cotensorator of an inverse image is compatible with the
  two unitors, in the monoidal structure the tensor powers are read in. With
  `pullbackCotensorator_assoc` these are the three coherences of the oplax monoidal structure on
  `j^*` for that structure, the oplax unit morphism being
  `DCAG.PullbackUnitSection.unitPullbackHom`.

## Implementation notes

A term in which an argument of type `AlgebraicGeometry.Scheme.Modules` stands where a sheaf of
modules over a differently-spelled sheaf of rings is expected is not type-correct at the
transparency the rewriting tactics check their motives at, so every `rw` in a goal containing it
fails, reporting a missing pattern, even where `rfl` closes the goal. The statements below are
therefore written with `DCAG.RelativeVeryAmple.tensorModules`,
`DCAG.AlgebraicGeometry.ProjChartPullbackCotensorator.tensorModulesMap` and
`DCAG.AmplePullbackPart1.tensorIsoTensorModules` rather than with the tensor product sheaf
applied to `Scheme.Modules` arguments, and the definitional equality is crossed once, inside a
proof given by `:=` or `exact`.

`DCAG.SheafOfModules.Strict.associator_eq`, `DCAG.SheafOfModules.leftUnitor_hom_eq` and
`DCAG.SheafOfModules.rightUnitor_hom_eq` are stated with the sealed
`DCAG.SheafOfModules.tensorObjIso` rather than with
`DCAG.AmplePullbackPart1.tensorIsoTensorModules`. The two are the same isomorphism,
`tensorIsoTensorModules_eq`, which is `DCAG.SheafOfModules.Invertible.tensorIso_eq_tensorObjIso`
at the scheme spelling. Every proof below in which the two meet goes through that equation, and
none unfolds `tensorObjIso`.

In the unitor coherences the two whiskered unit comparisons meet inside one composite, and a goal
naming both unit objects at once is not type-correct at that transparency either, so the
rebracketing cannot be done by `rw` or `simp`. It is done by `whiskerRight_comp_cancel₂`,
`whiskerLeft_comp_cancel₂`, `comp_comp_of_eq` and `comp_comp_inv_comp`, the same computations
stated in an abstract monoidal category with every object a variable; and `unitComparisonPullback`
names [Stacks, Tag 01CD]'s structure-sheaf comparison again at the scheme spellings, without which
a whiskering by it is elaborated in the ringed-space spelling of the category, where there is no
monoidal structure.

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA) — the tensor product of
  sheaves of modules.
* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB) — the tensor product of
  sheaves of modules on a ringed space, and its functoriality.
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD) — pullback commutes with
  the tensor product of sheaves of modules.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace AlgebraicGeometry
open RingedSpaceModuleAdjunction DCAG.RingedSpace

universe u

namespace DCAG.TensorSheafSpellingIso

/-! ### The functorial action of the tensor product sheaf, as a tensor product of morphisms -/

section Strict

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

variable (Z : RingedSpace.{u, u})

/-- The functorial action of the tensor product sheaf of [Stacks, Tag 01CB] is the tensor product
of morphisms of the monoidal structure of `DCAG.PullbackGradedAlgebra.monoidalCategory`. -/
theorem tensorSheafMap_eq_tensorHom
    {A A' B B' : SheafOfModules.{u} (structureRingSheaf Z)} (f : A ⟶ A') (g : B ⟶ B') :
    (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨Z.presheaf, Z.IsSheaf⟩)).map (X := (A, B)) (Y := (A', B')) (f, g)
      = f ⊗ₘ g :=
  (DCAG.TensorSheafDedup.tensorSheafMap_eq_sheafifyMap Z f g).trans
    (DCAG.SheafOfModules.tensorHom_eq_sheafify_map Z.presheaf
      (structureSheafRing Z).property f g).symm

/-- The functorial action of the tensor product sheaf in its first argument alone is the right
whiskering. -/
theorem tensorSheafMap_id_right_eq_whiskerRight
    {A A' : SheafOfModules.{u} (structureRingSheaf Z)} (f : A ⟶ A')
    (B : SheafOfModules.{u} (structureRingSheaf Z)) :
    (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨Z.presheaf, Z.IsSheaf⟩)).map (X := (A, B)) (Y := (A', B)) (f, 𝟙 B)
      = f ▷ B :=
  (tensorSheafMap_eq_tensorHom Z f (𝟙 B)).trans (MonoidalCategory.tensorHom_id f B)

end Strict

/-! ### The consequences at a scheme -/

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

/-! #### The comparison of the two tensor products is natural -/

variable (Y : Scheme.{u})

/-- The comparison of the monoidal tensor product with the tensor product sheaf is
`DCAG.SheafOfModules.tensorObjIso`, the spelling in which the structural morphisms of the tensor
product sheaf are compared with the monoidal ones. -/
theorem tensorIsoTensorModules_eq (A B : Y.Modules) :
    tensorIsoTensorModules Y A B
      = DCAG.SheafOfModules.tensorObjIso Y.presheaf
          (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf Y) A B :=
  DCAG.SheafOfModules.Invertible.tensorIso_eq_tensorObjIso Y.presheaf
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf Y) A B

/-- The comparison of the monoidal tensor product with the tensor product sheaf is natural in each
of its two variables. -/
theorem tensorIsoTensorModules_naturality {A A' B B' : Y.Modules} (f : A ⟶ A') (g : B ⟶ B') :
    (f ⊗ₘ g) ≫ (tensorIsoTensorModules Y A' B').hom
      = (tensorIsoTensorModules Y A B).hom ≫ tensorModulesMap Y f g := by
  rw [tensorIsoTensorModules_eq, tensorIsoTensorModules_eq]
  exact monoidalTensorIso_naturality Y f g

/-! #### The cotensorator is invertible -/

variable {Y' : Scheme.{u}} (j : Y' ⟶ Y)

/-- The cotensorator of an inverse image is invertible. -/
@[ega "0 4.3.3" "special case"]
instance isIso_pullbackCotensorator (A B : Y.Modules) :
    IsIso (pullbackCotensorator j A B) := by
  rw [pullbackCotensorator_eq]
  infer_instance

/-- The cotensorator followed by the comparison of the two tensor products on the target is the
image under `j^*` of the comparison of the two tensor products followed by the comparison of
[Stacks, Tag 01CD]. -/
theorem pullbackCotensorator_comp_tensorIso (A B : Y.Modules) :
    pullbackCotensorator j A B ≫
        (tensorIsoTensorModules Y' ((Scheme.Modules.pullback j).obj A)
          ((Scheme.Modules.pullback j).obj B)).hom
      = (Scheme.Modules.pullback j).map (tensorIsoTensorModules Y A B).hom ≫
        (pullbackTensorModules j A B).hom := by
  rw [pullbackCotensorator_eq, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-! #### The comparison at the unit object -/

/-- The comparison `j^*𝒪_{Y'} ≅ 𝒪_Y` at the monoidal unit is the structure-sheaf comparison of
[Stacks, Tag 01CD], conjugated by the comparison `DCAG.SectionRingGeometric.unitComparison` of
the two unit objects. -/
theorem unitPullbackHom_eq_pullbackUnitComparison :
    DCAG.PullbackUnitSection.unitPullbackHom j =
      (Scheme.Modules.pullback j).map (unitComparison Y).hom ≫
        DCAG.PullbackTensorCoherence.pullbackUnitComparison j.toLRSHom.toShHom ≫
          (unitComparison Y').inv :=
  rfl

/-! #### The identity law -/

/-! #### The composition law -/

section CompLaw

variable {W W' W'' : Scheme.{u}} (f : W ⟶ W') (g : W' ⟶ W'')

/-- The composition law for the pullback of sheaves of modules, `f^* g^* ≅ (f ≫ g)^*`, at the
`AlgebraicGeometry.Scheme.Modules.pullback` spelling of the inverse image. -/
def pullbackCompIso :
    Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f
      ≅ Scheme.Modules.pullback (f ≫ g) :=
  DCAG.PullbackTensorCoherence.pullbackCompIso
    (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom f))
    (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom g))

end CompLaw

/-! #### The associator -/

section AssocLaw

/-- The associator of the tensor product sheaf of [Stacks, Tag 01CA], at the scheme spelling: the
associator of the monoidal structure of `DCAG.PullbackGradedAlgebra.monoidalCategory`. -/
def tensorModulesAssociator (Z : Scheme.{u}) (A B C : Z.Modules) :
    tensorModules Z (tensorModules Z A B) C ≅ tensorModules Z A (tensorModules Z B C) :=
  @MonoidalCategoryStruct.associator _ _
    (DCAG.PullbackGradedAlgebra.monoidalCategory Z.toRingedSpace).toMonoidalCategoryStruct
    A B C

end AssocLaw

/-! #### The unitors -/

section UnitorLaws

/-- Cancelling an isomorphism at the end of a composite. -/
private theorem comp_comp_inv_comp {C : Type*} [Category C] {A B D E : C} (a : A ⟶ B) (b : B ⟶ D)
    (i : D ⟶ E) (i' : E ⟶ D) (h : i ≫ i' = 𝟙 D) : (a ≫ b ≫ i) ≫ i' = a ≫ b := by
  rw [Category.assoc, Category.assoc, h, Category.comp_id]

/-- Replacing two consecutive whiskerings by two others with the same composite. -/
private theorem whiskerRight_comp_cancel₂ {D : Type*} [Category D] [MonoidalCategory D]
    {U₀ U₁ U₂ U₃ V R : D} (a : U₀ ⟶ U₁) (b : U₁ ⟶ U₂) (c : U₀ ⟶ U₃) (d : U₃ ⟶ U₂)
    (h : a ≫ b = c ≫ d) (t : U₂ ⊗ V ⟶ R) :
    a ▷ V ≫ b ▷ V ≫ t = c ▷ V ≫ d ▷ V ≫ t := by
  rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, h,
    MonoidalCategory.comp_whiskerRight, Category.assoc]

/-- Rewriting the first two factors of a threefold composite by an equality of two-fold
composites. -/
private theorem comp_comp_of_eq {C : Type*} [Category C] {A B B' D E : C} (x : A ⟶ B) (y : B ⟶ D)
    (z : A ⟶ B') (w : B' ⟶ D) (h : x ≫ y = z ≫ w) (r : D ⟶ E) : z ≫ w ≫ r = x ≫ y ≫ r := by
  rw [← Category.assoc, ← h, Category.assoc]

/-- The left unit constraint of the tensor product sheaf of [Stacks, Tag 01CA], at the scheme
spelling: the left unitor of the monoidal structure of
`DCAG.PullbackGradedAlgebra.monoidalCategory`, whose unit object is the free rank-one sheaf
`DCAG.SectionRingGeometric.unitModule`. -/
def tensorModulesLeftUnitor (Z : Scheme.{u}) (A : Z.Modules) :
    tensorModules Z (unitModule Z) A ≅ A :=
  @MonoidalCategoryStruct.leftUnitor _ _
    (DCAG.PullbackGradedAlgebra.monoidalCategory Z.toRingedSpace).toMonoidalCategoryStruct A

/-- The left unitor of `DCAG.SheafOfModules.monoidalCategory`, written through the left unit
constraint of the tensor product sheaf. -/
private theorem leftUnitor_two_hom_eq (Z : Scheme.{u}) (A : Z.Modules) :
    (@MonoidalCategoryStruct.leftUnitor _ _
        (DCAG.SheafOfModules.monoidalCategory Z.presheaf
          (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf Z)).toMonoidalCategoryStruct
        A).hom
      = (tensorIsoTensorModules Z (unitModule Z) A).hom ≫ (tensorModulesLeftUnitor Z A).hom :=
  (DCAG.SheafOfModules.leftUnitor_hom_eq Z.presheaf
      (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf Z) A).trans
    (congrArg₂ (· ≫ ·) (congrArg Iso.hom (tensorIsoTensorModules_eq Z (unitModule Z) A)).symm
      (congrArg Iso.hom (DCAG.SheafOfModules.Strict_leftUnitor_eq Z.presheaf
        (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf Z) A)).symm)

/-- The left unitor of `DCAG.SheafOfModules.monoidalCategory`, written through the left unitor of
`DCAG.SheafInternalHom.schemeMonoidalCategory`: the two differ by the comparison of the two unit
objects whiskered into the first variable. -/
private theorem leftUnitor_monoidalCategory_hom (Z : Scheme.{u}) (A : Z.Modules) :
    (@MonoidalCategoryStruct.leftUnitor _ _
        (DCAG.SheafOfModules.monoidalCategory Z.presheaf
          (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf Z)).toMonoidalCategoryStruct
        A).hom
      = (unitComparison Z).inv ▷ A ≫ (λ_ A).hom :=
  AlgebraicGeometry.leftUnitor_sheafOfModulesMonoidal_hom Z.presheaf
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf Z) A

/-- The monoidal left unitor and the left unit constraint of the tensor product sheaf agree across
the comparison of the two tensor products, the two unit objects being matched by
`DCAG.SectionRingGeometric.unitComparison`. -/
theorem leftUnitor_hom_tensorIsoTensorModules (Z : Scheme.{u}) (A : Z.Modules) :
    (unitComparison Z).inv ▷ A ≫ (λ_ A).hom
      = (tensorIsoTensorModules Z (unitModule Z) A).hom ≫ (tensorModulesLeftUnitor Z A).hom :=
  (leftUnitor_monoidalCategory_hom Z A).symm.trans (leftUnitor_two_hom_eq Z A)

/-- The monoidal left unitor, written through the comparison of the two unit objects, the
comparison of the two tensor products and the left unit constraint of the tensor product sheaf. -/
theorem leftUnitor_hom_eq_tensorModulesLeftUnitor (Z : Scheme.{u}) (A : Z.Modules) :
    (λ_ A).hom = (unitComparison Z).hom ▷ A ≫
      (tensorIsoTensorModules Z (unitModule Z) A).hom ≫ (tensorModulesLeftUnitor Z A).hom := by
  rw [← leftUnitor_hom_tensorIsoTensorModules, ← Category.assoc,
    ← MonoidalCategory.comp_whiskerRight, Iso.hom_inv_id, MonoidalCategory.id_whiskerRight,
    Category.id_comp]

/-- The structure-sheaf comparison of [Stacks, Tag 01CD], `j^*𝒪_Y ⟶ 𝒪_{Y'}`, at the scheme
spellings of the inverse image and of the free rank-one sheaf. -/
def unitComparisonPullback :
    (Scheme.Modules.pullback j).obj (unitModule Y) ⟶ unitModule Y' :=
  DCAG.PullbackTensorCoherence.pullbackUnitComparison
    (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom j))

/-- The comparison of [Stacks, Tag 01CD] is compatible with the left unit constraint of the tensor
product sheaf, in the `tensorModules` spelling. -/
theorem pullbackTensorModules_leftUnitor (A : Y.Modules) :
    (Scheme.Modules.pullback j).map (tensorModulesLeftUnitor Y A).hom
      = (pullbackTensorModules j (unitModule Y) A).hom ≫
        tensorModulesMap Y' (unitComparisonPullback Y j)
            (𝟙 ((Scheme.Modules.pullback j).obj A)) ≫
          (tensorModulesLeftUnitor Y' ((Scheme.Modules.pullback j).obj A)).hom :=
  (DCAG.PullbackTensorCoherence.pullbackTensorComparison_leftUnitor
      (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom j)) A).trans
    (congrArg (fun z => (pullbackTensorModules j (unitModule Y) A).hom ≫ z ≫
        (tensorModulesLeftUnitor Y' ((Scheme.Modules.pullback j).obj A)).hom)
      (tensorSheafMap_id_right_eq_whiskerRight Y'.toRingedSpace
        (DCAG.PullbackTensorCoherence.pullbackUnitComparison
          (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom j)))
        ((Scheme.Modules.pullback j).obj A)).symm)

/-- The structure-sheaf comparison of [Stacks, Tag 01CD] read at the monoidal unit, followed by the
comparison of the two unit objects on the target, is the image of that comparison on the source
followed by `unitComparisonPullback`. -/
theorem unitPullbackHom_comp_unitComparison :
    DCAG.PullbackUnitSection.unitPullbackHom j ≫ (unitComparison Y').hom
      = (Scheme.Modules.pullback j).map (unitComparison Y).hom ≫ unitComparisonPullback Y j :=
  (congrArg (fun z => z ≫ (unitComparison Y').hom)
      (unitPullbackHom_eq_pullbackUnitComparison Y j)).trans
    (comp_comp_inv_comp _ _ _ _ (unitComparison Y').inv_hom_id)

/-- The image under `j^*` of the left unitor, written out in the tensor product sheaf spelling. -/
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

/-- The cotensorator at the free rank-one sheaf, followed by the structure-sheaf comparison of
[Stacks, Tag 01CD] in the first factor and by the comparison of the two tensor products, is the
comparison of [Stacks, Tag 01CD] in the first factor alone. -/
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
  (congrArg (fun z => pullbackCotensorator j (𝟙_ Y.Modules) A ≫
        (DCAG.PullbackUnitSection.unitPullbackHom j ▷ (Scheme.Modules.pullback j).obj A) ≫ z)
      (leftUnitor_hom_eq_tensorModulesLeftUnitor Y'
        ((Scheme.Modules.pullback j).obj A))).trans
    ((congrArg (fun z => pullbackCotensorator j (𝟙_ Y.Modules) A ≫ z)
        (whiskerRight_comp_cancel₂ _ _ _ _ (unitPullbackHom_comp_unitComparison Y j) _)).trans
      ((comp_comp_of_eq _ _ _ _
          (DCAG.AlgebraicGeometry.ProjChartPullbackCotensorator.pullbackCotensorator_whiskerRight
            j (unitComparison Y).hom A) _).trans
        (congrArg (fun z => (Scheme.Modules.pullback j).map ((unitComparison Y).hom ▷ A) ≫ z)
          ((DCAG.SheafOfModules.comp_assoc₃ _ _ _ _).symm.trans
            ((congrArg (fun z => z ≫
                  (tensorModulesLeftUnitor Y' ((Scheme.Modules.pullback j).obj A)).hom)
                (leftUnitor_aux_mid Y j A)).trans
              (DCAG.SheafOfModules.comp_assoc₃ _ _ _ _))))))

/-- The left unit law for the cotensorator of an inverse image, in the monoidal structure
`DCAG.SheafInternalHom.schemeMonoidalCategory` the tensor powers are read in: the cotensorator at
the unit object, followed by the structure-sheaf comparison in the first factor, is the left
unitor. -/
theorem pullbackCotensorator_leftUnitor (A : Y.Modules) :
    (Scheme.Modules.pullback j).map (λ_ A).hom
      = pullbackCotensorator j (𝟙_ Y.Modules) A ≫
        (DCAG.PullbackUnitSection.unitPullbackHom j ▷ (Scheme.Modules.pullback j).obj A) ≫
          (λ_ ((Scheme.Modules.pullback j).obj A)).hom :=
  (leftUnitor_aux_left Y j A).trans (leftUnitor_aux_right Y j A).symm

end UnitorLaws

end Scheme

end DCAG.TensorSheafSpellingIso

end
