/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorSheafCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrict
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerMultiplication

/-!
# The associator and the unitors of the tensor product sheaf

## Main definitions

* `DCAG.SheafOfModules.tensorSheafAssociator`, `DCAG.SheafOfModules.tensorSheafLeftUnitor`: the
  associator and the left unitor, formed from those of presheaves of modules.

## Main results

* `DCAG.SheafOfModules.assoc_key`: the associator is that of the localized monoidal structure.
* `DCAG.SheafOfModules.tensorHom_eq_sheafify_map`: the tensor product of morphisms is the
  sheafification of that of presheaves of modules.

## References

* [The Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [The Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
* [The Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public section

open CategoryTheory MonoidalCategory Localization

universe v u w

namespace DCAG.SheafOfModules

attribute [local implicit_reducible]
  TensorSheafification.structureSheaf TensorSheafification.sheafify Tensor.ringSheaf

attribute [local instance] monoidalCategoryPresheafOfModules symmetricCategoryPresheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- Reassociation of a four-fold composite. -/
theorem comp_assoc₃ {D : Type*} [Category D] {W X Y Z Z' : D}
    (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) (d : Z ⟶ Z') :
    (a ≫ b ≫ c) ≫ d = a ≫ b ≫ c ≫ d := by
  simp

/-! ### The two forms of sheafification -/

/-- The isomorphism `sheafificationIso` between Mathlib's sheafification and
`Tensor.sheafification`, over `structureSheaf`. -/
noncomputable def sheafifyIsoSheafification :
    TensorSheafification.sheafify O hO ≅
      (Tensor.sheafification
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩ :
        PresheafOfModules.{w} (TensorSheafification.structureSheaf O hO).obj ⥤
          SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :=
  Tensor.sheafificationIso
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩

/-- Mathlib's sheafification of the tensor product of presheaves of modules is the tensor product
sheaf. -/
noncomputable def sheafifyIsoSheafTensor
    (F G : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    (TensorSheafification.sheafify O hO).obj (F.val ⊗ G.val) ≅
      ((Tensor.sheafTensor.{u, v, w, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).obj F).obj G :=
  (sheafifyIsoSheafification O hO).app (F.val ⊗ G.val)

/-- The units of `sheafificationForgetAdjunction` and `sheafificationAdjunction` agree. -/
private theorem sheafificationForgetAdjunction_unit_app_eq (R : Sheaf J CommRingCat.{w})
    (Q : PresheafOfModules.{w} (Tensor.ringSheaf R).obj) :
    (Tensor.sheafificationForgetAdjunction R).unit.app Q =
      (Tensor.sheafificationAdjunction R).unit.app Q :=
  PresheafOfModules.hom_ext fun X ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
    Tensor.sheafificationForgetAdjunction_unit_app_app_apply R Q X x)

/-- Mathlib's sheafification of the unit, composed with Mathlib's counit, is `sheafificationIso`. -/
private theorem sheafification_map_unit_comp_counit (R : Sheaf J CommRingCat.{w})
    (Q : PresheafOfModules.{w} (Tensor.ringSheaf R).obj) :
    (PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj)).map
        ((Tensor.sheafificationForgetAdjunction R).unit.app Q) ≫
        (PresheafOfModules.sheafificationAdjunction (𝟙 (Tensor.ringSheaf R).obj)).counit.app
          ((Tensor.sheafification R).obj Q) =
      (Tensor.sheafificationIso R).hom.app Q := by
  rw [sheafificationForgetAdjunction_unit_app_eq]
  refine ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (Tensor.ringSheaf R).obj)).homEquiv_counit _ _ _).symm.trans ?_
  rw [Equiv.symm_apply_eq, Adjunction.homEquiv_unit]
  exact (Tensor.unit_comp_sheafificationIso_hom_app R Q).symm

/-- The canonical morphism from the tensor product of presheaves of modules to the tensor product
sheaf. -/
noncomputable def toSheafTensor
    (M N : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    M.val ⊗ N.val ⟶ (((Tensor.sheafTensor.{u, v, w, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).obj M).obj
          N).val :=
  (Tensor.sheafificationForgetAdjunction
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).unit.app
      (M.val ⊗ N.val)

/-- Mathlib's sheafification of `toSheafTensor`, composed with Mathlib's counit, is
`sheafificationIso`. -/
private theorem sheafify_map_toSheafTensor_comp_sheafifyValIso_hom
    (M N : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    (TensorSheafification.sheafify O hO).map (toSheafTensor O hO M N) ≫
        (sheafifyValIso O hO (((Tensor.sheafTensor.{u, v, w, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).obj M).obj
          N)).hom =
      (sheafifyIsoSheafTensor O hO M N).hom :=
  sheafification_map_unit_comp_counit
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩ (M.val ⊗ N.val)

/-- Mathlib's sheafification of `toSheafTensor` is `sheafificationIso` composed with the inverse of
Mathlib's counit. -/
private theorem sheafify_map_toSheafTensor_eq
    (M N : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    (TensorSheafification.sheafify O hO).map (toSheafTensor O hO M N) =
      (sheafifyIsoSheafTensor O hO M N).hom ≫
        (sheafifyValIso O hO (((Tensor.sheafTensor.{u, v, w, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).obj M).obj
          N)).inv :=
  (Iso.eq_comp_inv _).mpr (sheafify_map_toSheafTensor_comp_sheafifyValIso_hom O hO M N)

/-- Mathlib's sheafification of `toSheafTensor` is an isomorphism. -/
theorem isIso_sheafify_map_toSheafTensor
    (M N : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    IsIso ((TensorSheafification.sheafify O hO).map (toSheafTensor O hO M N)) := by
  rw [sheafify_map_toSheafTensor_eq]
  exact (sheafifyIsoSheafTensor O hO M N ≪≫ (sheafifyValIso O hO _).symm).isIso_hom

/-- The counits of the two sheafifications correspond under `sheafificationIso`. -/
private theorem sheafificationIso_hom_app_comp_counit
    (F : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    (sheafifyIsoSheafification O hO).hom.app F.val ≫
        (Tensor.sheafificationAdjunction
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).counit.app F =
      (sheafifyValIso O hO F).hom := by
  rw [sheafifyIsoSheafification, Tensor.sheafificationIso_def]
  exact Adjunction.leftAdjointUniq_hom_app_counit _ _ F

/-- The morphisms out of the two sheafifications that a morphism from a presheaf to a sheaf of
modules defines correspond under `sheafificationIso`. -/
private theorem sheafificationIso_hom_app_comp_map_comp_counit
    {P : PresheafOfModules.{w} (TensorSheafification.structureSheaf O hO).obj}
    {F : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)} (f : P ⟶ F.val) :
    (sheafifyIsoSheafification O hO).hom.app P ≫
        (Tensor.sheafification
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).map f ≫
          (Tensor.sheafificationAdjunction
            ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).counit.app
              F =
      (TensorSheafification.sheafify O hO).map f ≫ (sheafifyValIso O hO F).hom := by
  rw [← sheafificationIso_hom_app_comp_counit]
  exact ((sheafifyIsoSheafification O hO).hom.naturality_assoc
      f _).symm

/-- The left unitor of the tensor product sheaf, formed from that of presheaves of modules. -/
noncomputable def tensorSheafLeftUnitor
    (M : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂
      CommRingCat RingCat) (hO)⟩).obj ((SheafOfModules.unit
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)))).obj (M)) ≅ M :=
  (Tensor.sheafification
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).mapIso
      (λ_ M.val) ≪≫
    (asIso (Tensor.sheafificationAdjunction
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).counit).app M

/-- The isomorphism between the sheafification of `(M ⊗ N) ⊗ P` and the tensor product sheaf of `M`,
`N` and `P`, bracketed to the left. -/
noncomputable def tensorSheafAssocLeft
    (M N P : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj ((M.val ⊗ N.val) ⊗ P.val) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O)
        (forget₂
        CommRingCat RingCat) (hO)⟩).obj ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
          (J := J)
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat
          RingCat) hO⟩).obj M).obj N))).obj (P)) :=
  @asIso _ _ _ _ ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map
      (toSheafTensor O hO M N ▷ P.val))
    (DCAG.SheafOfModules.TensorSheafification.isIso_sheafify_map_whiskerRight O hO _ P.val
      (isIso_sheafify_map_toSheafTensor O hO M N)) ≪≫
    sheafifyIsoSheafTensor O hO
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).obj M).obj
            N) P

/-- The isomorphism between the sheafification of `M ⊗ (N ⊗ P)` and the tensor product sheaf of `M`,
`N` and `P`, bracketed to the right. -/
noncomputable def tensorSheafAssocRight
    (M N P : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj (M.val ⊗ N.val ⊗ P.val) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O)
        (forget₂
        CommRingCat RingCat) (hO)⟩).obj (M)).obj
          ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w,
        w} (J := J)
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).obj N).obj
          P))) :=
  @asIso _ _ _ _ ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map
      (M.val ◁ toSheafTensor O hO N P))
    (DCAG.SheafOfModules.TensorSheafification.isIso_sheafify_map_whiskerLeft O hO M.val _
      (isIso_sheafify_map_toSheafTensor O hO N P)) ≪≫
    sheafifyIsoSheafTensor O hO M
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).obj N).obj P)

/-- The comparison `DCAG.SheafOfModules.tensorSheafAssocLeft`, as a morphism. -/
theorem tensorSheafAssocLeft_hom
    (M N P : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    (tensorSheafAssocLeft O hO M N P).hom =
      (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map
          (toSheafTensor O hO M N ▷ P.val) ≫
        (sheafifyIsoSheafTensor O hO
          (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).obj M).obj
            N) P).hom :=
  rfl

/-- The comparison `DCAG.SheafOfModules.tensorSheafAssocRight`, as a morphism. -/
theorem tensorSheafAssocRight_hom
    (M N P : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    (tensorSheafAssocRight O hO M N P).hom =
      (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map
          (M.val ◁ toSheafTensor O hO N P) ≫
        (sheafifyIsoSheafTensor O hO M
          (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).obj N).obj
            P)).hom :=
  rfl

/-- The associativity constraint of the tensor product sheaf. -/
noncomputable def tensorSheafAssociator
    (M N P : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂
      CommRingCat RingCat) (hO)⟩).obj ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
        (J := J)
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).obj M).obj
          N))).obj (P)) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O)
        (forget₂
        CommRingCat RingCat) (hO)⟩).obj (M)).obj
          ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w,
        w} (J := J)
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).obj N).obj
          P))) :=
  (tensorSheafAssocLeft O hO M N P).symm ≪≫
    (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).mapIso (α_ M.val N.val P.val) ≪≫
      tensorSheafAssocRight O hO M N P

section Localized

attribute [local instance] monoidalCategory

/-- The morphism `tensorObjIso.hom` in terms of `sheafifyTensorIso`. -/
theorem tensorObjIso_hom_eq
    (F G : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    (tensorObjIso O hO F G).hom =
      ((sheafifyValIso O hO F).inv ⊗ₘ (sheafifyValIso O hO G).inv) ≫
        (sheafifyTensorIso O hO F.val G.val).hom ≫
          (sheafifyIsoSheafTensor O hO F G).hom := by
  exact congrArg _ (tensorObjIso_def ..)

/-- The morphism `tensorObjIso.inv` in terms of `sheafifyTensorIso`. -/
theorem tensorObjIso_inv_eq
    (F G : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    (tensorObjIso O hO F G).inv =
      (sheafifyIsoSheafTensor O hO F G).inv ≫
        (sheafifyTensorIso O hO F.val G.val).inv ≫
          ((sheafifyValIso O hO F).hom ⊗ₘ (sheafifyValIso O hO G).hom) := by
  exact congrArg _ (tensorObjIso_def ..)

/-- The isomorphism `sheafifyTensorIso` is natural in the first argument. -/
theorem sheafifyTensorIso_hom_natural_left
    {P₁ P₂ : PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO).obj} (f : P₁ ⟶ P₂)
    (Q : PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).obj)
      :
    (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map f ▷
      (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj Q ≫
        (sheafifyTensorIso O hO P₂ Q).hom =
      (sheafifyTensorIso O hO P₁ Q).hom ≫ (DCAG.SheafOfModules.TensorSheafification.sheafify O
        hO).map (f ▷ Q) :=
  Localization.Monoidal.μ_natural_left (sheafifyFunctor O hO) (localIso (J := J) O)
    (sheafifyUnitIso O hO) f Q

/-- The inverse of `sheafifyTensorIso` is natural in the first argument. -/
theorem sheafifyTensorIso_inv_natural_left
    {P₁ P₂ : PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO).obj} (f : P₁ ⟶ P₂)
    (Q : PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).obj)
      :
    (sheafifyTensorIso O hO P₁ Q).inv ≫
        (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map f ▷
          (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj Q =
      (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map (f ▷ Q) ≫
        (sheafifyTensorIso O hO P₂ Q).inv :=
  Localization.Monoidal.μ_inv_natural_left (sheafifyFunctor O hO) (localIso (J := J) O)
    (sheafifyUnitIso O hO) f Q

/-- The isomorphism `sheafifyTensorIso` is natural in the second argument. -/
theorem sheafifyTensorIso_hom_natural_right
    (P : PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).obj)
    {Q₁ Q₂ : PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO).obj} (g : Q₁ ⟶ Q₂) :
    (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj P ◁
      (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map g ≫
        (sheafifyTensorIso O hO P Q₂).hom =
      (sheafifyTensorIso O hO P Q₁).hom ≫ (DCAG.SheafOfModules.TensorSheafification.sheafify O
        hO).map (P ◁ g) :=
  Localization.Monoidal.μ_natural_right (sheafifyFunctor O hO) (localIso (J := J) O)
    (sheafifyUnitIso O hO) P g

/-- The isomorphism `sheafifyTensorIso` is natural in both arguments. -/
theorem sheafifyTensorIso_hom_natural
    {P₁ P₂ Q₁ Q₂ : PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf
      O hO).obj}
    (f : P₁ ⟶ P₂) (g : Q₁ ⟶ Q₂) :
    ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map f ⊗ₘ
      (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map g) ≫
        (sheafifyTensorIso O hO P₂ Q₂).hom =
      (sheafifyTensorIso O hO P₁ Q₁).hom ≫ (DCAG.SheafOfModules.TensorSheafification.sheafify O
        hO).map (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc,
    sheafifyTensorIso_hom_natural_right, ← Category.assoc,
    sheafifyTensorIso_hom_natural_left, Category.assoc,
    ← (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map_comp, ←
      MonoidalCategory.tensorHom_def]

/-- The left unitor of the localized monoidal structure, at a sheafified presheaf. -/
theorem localized_leftUnitor_hom
    (A : PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).obj)
      :
    (λ_ ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj A)).hom =
      (sheafifyUnitIso O hO).inv ▷ ((DCAG.SheafOfModules.TensorSheafification.sheafify O
        hO).obj A) ≫
        (sheafifyTensorIso O hO
            (𝟙_ (PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
              hO).obj)) A).hom ≫
          (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map (λ_ A).hom :=
  Localization.Monoidal.leftUnitor_hom_app (sheafifyFunctor O hO) (localIso (J := J) O)
    (sheafifyUnitIso O hO) A

/-- The right unitor of the localized monoidal structure, at a sheafified presheaf. -/
theorem localized_rightUnitor_hom
    (A : PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).obj)
      :
    (ρ_ ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj A)).hom =
      ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj A) ◁
          (sheafifyUnitIso O hO).inv ≫
        (sheafifyTensorIso O hO A
            (𝟙_ (PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
              hO).obj))).hom ≫
          (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map (ρ_ A).hom :=
  Localization.Monoidal.rightUnitor_hom_app (sheafifyFunctor O hO) (localIso (J := J) O)
    (sheafifyUnitIso O hO) A

/-- The associator of the localized monoidal structure, at sheafified presheaves. -/
theorem localized_associator_hom
    (A B D : PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO).obj) :
    (α_ ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj A)
      ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj B)
        ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj D)).hom =
      (sheafifyTensorIso O hO A B).hom ▷ ((DCAG.SheafOfModules.TensorSheafification.sheafify O
        hO).obj D) ≫
        (sheafifyTensorIso O hO (A ⊗ B) D).hom ≫
          (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map (α_ A B D).hom ≫
            (sheafifyTensorIso O hO A (B ⊗ D)).inv ≫
              ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj A) ◁
                (sheafifyTensorIso O hO B D).inv := by
  have h : (α_ ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj A)
    ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj B)
        ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj D)).hom =
      ((sheafifyTensorIso O hO A B).hom ⊗ₘ 𝟙
        ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj D)) ≫
        (sheafifyTensorIso O hO (A ⊗ B) D).hom ≫
          (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map (α_ A B D).hom ≫
            (sheafifyTensorIso O hO A (B ⊗ D)).inv ≫
              (𝟙 ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj A) ⊗ₘ
                (sheafifyTensorIso O hO B D).inv) :=
    Localization.Monoidal.associator_hom_app (sheafifyFunctor O hO) (localIso (J := J) O)
      (sheafifyUnitIso O hO) A B D
  rw [h, MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]

section Braided

attribute [local instance] braidedCategory

/-- The braiding of the localized monoidal structure, at sheafified presheaves. -/
theorem localized_braiding_hom
    (A B : PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO).obj) :
    (β_ ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj A)
      ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj B)).hom =
      (sheafifyTensorIso O hO A B).hom ≫
        (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map (β_ A B).hom ≫
          (sheafifyTensorIso O hO B A).inv :=
  Localization.Monoidal.β_hom_app (sheafifyFunctor O hO) (localIso (J := J) O)
    (sheafifyUnitIso O hO) A B

end Braided

/-- The isomorphism `tensorSheafAssocLeft` in terms of `tensorObjIso`. -/
theorem assoc_step_left
    (M N P : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    (tensorSheafAssocLeft O hO M N P).hom ≫
        (tensorObjIso O hO ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).obj M).obj
            N)) P).inv =
      (sheafifyTensorIso O hO (M.val ⊗ N.val) P.val).inv ≫
        ((sheafifyIsoSheafTensor O hO M N).hom ⊗ₘ (sheafifyValIso O hO P).hom) := by
  rw [tensorSheafAssocLeft_hom, tensorObjIso_inv_eq, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← reassoc_of% (sheafifyTensorIso_inv_natural_left O hO (toSheafTensor O hO M N) P.val),
    ← MonoidalCategory.tensorHom_id,
    MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp,
    sheafify_map_toSheafTensor_comp_sheafifyValIso_hom]

/-- The sheafification of the associator of presheaves of modules in terms of the localized monoidal
structure. -/
theorem assoc_step_mid
    (M N P : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    ((sheafifyIsoSheafTensor O hO M N).hom ⊗ₘ (sheafifyValIso O hO P).hom) ≫
        ((tensorObjIso O hO M N).inv ▷ P) ≫ (α_ M N P).hom ≫
          (M ◁ (tensorObjIso O hO N P).hom) ≫
            (tensorObjIso O hO M ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
              ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).obj
                N).obj P))).hom =
      ((sheafifyTensorIso O hO M.val N.val).inv ▷
            (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj P.val) ≫
        (α_ ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj M.val)
          ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj N.val)
            ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj P.val)).hom ≫
          ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj M.val ◁
            (sheafifyTensorIso O hO N.val P.val).hom) ≫
            (sheafifyTensorIso O hO M.val (N.val ⊗ P.val)).hom ≫
              (tensorSheafAssocRight O hO M N P).hom := by
  rw [tensorObjIso_inv_eq, tensorObjIso_hom_eq, tensorObjIso_hom_eq, tensorSheafAssocRight_hom]
  rw [← reassoc_of% (sheafifyTensorIso_hom_natural_right O hO M.val (toSheafTensor O hO N P)),
    sheafify_map_toSheafTensor_eq]
  simp only [MonoidalCategory.tensorHom_def, Category.assoc,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whisker_exchange_assoc,
    MonoidalCategory.associator_naturality_left_assoc,
    MonoidalCategory.associator_naturality_middle_assoc,
    MonoidalCategory.associator_naturality_right_assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
    Iso.hom_inv_id, Iso.hom_inv_id_assoc,
    MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- The associator of the tensor product sheaf corresponds under `tensorObjIso` to that of the
localized monoidal structure. -/
theorem assoc_key
    (M N P : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    (tensorSheafAssocLeft O hO M N P).hom ≫
        (tensorObjIso O hO ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).obj M).obj
            N)) P).inv ≫
          ((tensorObjIso O hO M N).inv ▷ P) ≫ (α_ M N P).hom ≫
            (M ◁ (tensorObjIso O hO N P).hom) ≫
              (tensorObjIso O hO M ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
                ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).obj
                  N).obj P))).hom =
      (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map (α_ M.val N.val P.val).hom ≫
        (tensorSheafAssocRight O hO M N P).hom := by
  rw [reassoc_of% (assoc_step_left O hO M N P), assoc_step_mid, localized_associator_hom]
  simp only [Category.assoc, MonoidalCategory.inv_hom_whiskerRight_assoc,
    Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_inv_hom_assoc]

section AssociatorData

/-- The associativity constraint of the tensor product sheaf is the associator of the strict
monoidal structure. -/
private theorem strictAssociator_eq
    (M N P : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    MonoidalCategoryStruct.associator (self := Strict.monoidalCategoryStruct O hO) M N P =
      tensorSheafAssociator O hO M N P := by
  apply Iso.ext
  rw [Strict.associator_eq]
  simp only [tensorSheafAssociator, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
    MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom, Functor.mapIso_hom,
    Category.assoc]
  rw [Iso.eq_inv_comp]
  exact assoc_key O hO M N P

end AssociatorData

/-- The left unit constraint of an object, computed on an isomorphic object. -/
private lemma whiskerLeft_inv_leftUnitor_hom {A : Type*} [Category* A] [MonoidalCategory A]
    {X M : A} (e : X ≅ M) : 𝟙_ A ◁ e.inv ≫ (λ_ X).hom ≫ e.hom = (λ_ M).hom := by
  rw [← Category.assoc, MonoidalCategory.leftUnitor_naturality, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The right unit constraint of an object, computed on an isomorphic object. -/
private lemma inv_whiskerRight_rightUnitor_hom {A : Type*} [Category* A] [MonoidalCategory A]
    {X M : A} (e : X ≅ M) : e.inv ▷ 𝟙_ A ≫ (ρ_ X).hom ≫ e.hom = (ρ_ M).hom := by
  rw [← Category.assoc, MonoidalCategory.rightUnitor_naturality, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The left unit constraint of the tensor product sheaf is the one of the localized monoidal
structure. -/
theorem leftUnitor_hom_eq
    (M : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    (λ_ M).hom = (tensorObjIso O hO (SheafOfModules.unit _) M).hom ≫
      (tensorSheafLeftUnitor O hO M).hom := by
  have h2 := localized_leftUnitor_hom O hO M.val
  have h1 := whiskerLeft_inv_leftUnitor_hom (sheafifyValIso O hO M)
  have hR : ((sheafifyUnitIso O hO).inv ⊗ₘ (sheafifyValIso O hO M).inv) ≫
        (sheafifyTensorIso O hO
          (𝟙_ (PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
            hO).obj)) M.val).hom =
      𝟙_ (SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) ◁
          (sheafifyValIso O hO M).inv ≫
        (sheafifyUnitIso O hO).inv ▷ ((DCAG.SheafOfModules.TensorSheafification.sheafify O
          hO).obj M.val) ≫
          (sheafifyTensorIso O hO
            (𝟙_ (PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
              hO).obj)) M.val).hom :=
    MonoidalCategory.tensorHom_def'_assoc _ _ _
  have key : (λ_ M).hom =
      (((sheafifyUnitIso O hO).inv ⊗ₘ (sheafifyValIso O hO M).inv) ≫
          (sheafifyTensorIso O hO
            (𝟙_ (PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
              hO).obj)) M.val).hom) ≫
        ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map (λ_ M.val).hom ≫
          (sheafifyValIso O hO M).hom) := by
    rw [← h1, h2, hR]
    simp only [Category.assoc]
  refine key.trans ?_
  rw [tensorObjIso_hom_eq]
  simp only [Category.assoc]
  exact congrArg (_ ≫ _ ≫ ·)
    (sheafificationIso_hom_app_comp_map_comp_counit O hO (λ_ M.val).hom).symm

/-- The right unit constraint of the tensor product sheaf is the one of the localized monoidal
structure. -/
theorem rightUnitor_hom_eq
    (M : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    (ρ_ M).hom = (tensorObjIso O hO M (SheafOfModules.unit _)).hom ≫
      (tensorLeftFunctorObjUnitIso O hO M).hom := by
  have h2 := localized_rightUnitor_hom O hO M.val
  have h1 := inv_whiskerRight_rightUnitor_hom (sheafifyValIso O hO M)
  have hR : ((sheafifyValIso O hO M).inv ⊗ₘ (sheafifyUnitIso O hO).inv) ≫
        (sheafifyTensorIso O hO M.val
          (𝟙_ (PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
            hO).obj))).hom =
      (sheafifyValIso O hO M).inv ▷
          𝟙_ (SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) ≫
        ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj M.val) ◁
          (sheafifyUnitIso O hO).inv ≫
          (sheafifyTensorIso O hO M.val
            (𝟙_ (PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
              hO).obj))).hom :=
    MonoidalCategory.tensorHom_def_assoc _ _ _
  have key : (ρ_ M).hom =
      (((sheafifyValIso O hO M).inv ⊗ₘ (sheafifyUnitIso O hO).inv) ≫ (sheafifyTensorIso O hO M.val
            (𝟙_ (PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
              hO).obj))).hom) ≫
        ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map (ρ_ M.val).hom ≫
          (sheafifyValIso O hO M).hom) := by
    rw [← h1, h2, hR]
    simp only [Category.assoc]
  refine key.trans ?_
  rw [tensorObjIso_hom_eq]
  simp only [Category.assoc]
  exact congrArg (_ ≫ _ ≫ ·)
    (sheafificationIso_hom_app_comp_map_comp_counit O hO (ρ_ M.val).hom).symm

section Braided2

attribute [local instance] braidedCategory

/-- The symmetry constraint of the tensor product sheaf is the braiding of the localized monoidal
structure. -/
theorem braiding_hom_eq
    (M N : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    (β_ M N).hom ≫ (tensorObjIso O hO N M).hom =
      (tensorObjIso O hO M N).hom ≫ (tensorSheafBraiding O hO M N).hom := by
  have h1 := BraidedCategory.braiding_naturality
    (sheafifyValIso O hO M).inv (sheafifyValIso O hO N).inv
  have h2 := localized_braiding_hom O hO M.val N.val
  simp only [tensorObjIso_hom_eq, Category.assoc]
  rw [← Category.assoc, ← h1, h2]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg (_ ≫ _ ≫ ·) ((sheafifyIsoSheafification O hO).hom.naturality
      (β_ M.val N.val).hom)

end Braided2

section Braided3

attribute [local instance] braidedCategory

/-- The symmetry constraint of the tensor product sheaf is the braiding of the strict monoidal
structure. -/
private theorem strictBraiding_eq
    (M N : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    Strict.braiding O hO M N = tensorSheafBraiding O hO M N := by
  apply Iso.ext
  change (tensorObjIso O hO M N).inv ≫ (β_ M N).hom ≫ (tensorObjIso O hO N M).hom = _
  rw [braiding_hom_eq]
  exact (tensorObjIso O hO M N).inv_hom_id_assoc _

end Braided3

/-- Sheafification of a morphism of sheaves of modules, compared with the counit. -/
theorem sheafifyValIso_hom_naturality
    {X Y : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)} (f :
      X ⟶ Y) :
    (sheafifyValIso O hO X).hom ≫ f =
      (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map f.val ≫ (sheafifyValIso O hO
        Y).hom :=
  ((DCAG.SheafOfModules.TensorSheafification.sheafifyAdjunction O hO).counit.naturality f).symm

/-- The tensor product of morphisms of sheaves of modules is the sheafification of the tensor
product of the morphisms of presheaves. -/
private theorem strictTensorHom_eq
    {X₁ Y₁ X₂ Y₂ : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO)}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    MonoidalCategoryStruct.tensorHom (self := Strict.monoidalCategoryStruct O hO) f g =
      (Tensor.sheafification
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).map
          (f.val ⊗ₘ g.val) := by
  have conj : ∀ {X Y : SheafOfModules.{w}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)} (f : X ⟶ Y),
      (sheafifyValIso O hO X).hom ≫ f ≫ (sheafifyValIso O hO Y).inv =
        (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map f.val := fun f => by
    rw [← Category.assoc, sheafifyValIso_hom_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [Strict.tensorHom_eq, tensorObjIso_inv_eq, tensorObjIso_hom_eq]
  simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc, conj]
  rw [reassoc_of% (sheafifyTensorIso_hom_natural O hO f.val g.val), Iso.inv_hom_id_assoc]
  exact NatIso.naturality_1 (sheafifyIsoSheafification O hO) (f.val ⊗ₘ g.val)

section Payoff

attribute [local instance] Strict.monoidalCategory Strict.braidedCategory

/-- The associator of the strict monoidal structure is the associativity constraint of the
tensor product sheaf. -/
theorem associator_eq_tensorSheafAssociator
    (M N P : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    α_ M N P = tensorSheafAssociator O hO M N P :=
  strictAssociator_eq O hO M N P

/-- The left unitor of the strict monoidal structure is the left unit constraint of the tensor
product sheaf. -/
theorem leftUnitor_eq_tensorSheafLeftUnitor
    (M : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    λ_ M = tensorSheafLeftUnitor O hO M := by
  change MonoidalCategoryStruct.leftUnitor (self := Strict.monoidalCategoryStruct O hO) M = _
  apply Iso.ext
  rw [Strict.leftUnitor_eq]
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [leftUnitor_hom_eq]
  exact (tensorObjIso O hO (SheafOfModules.unit
    (TensorSheafification.structureSheaf O hO)) M).inv_hom_id_assoc _

/-- The right unitor of the strict monoidal structure is the right unit constraint of the tensor
product sheaf. -/
theorem rightUnitor_eq_tensorSheafRightUnitor
    (M : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    ρ_ M = tensorLeftFunctorObjUnitIso O hO M := by
  change MonoidalCategoryStruct.rightUnitor (self := Strict.monoidalCategoryStruct O hO) M = _
  apply Iso.ext
  rw [Strict.rightUnitor_eq]
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [rightUnitor_hom_eq]
  exact Iso.inv_hom_id_assoc _ _

/-- The braiding of the strict monoidal structure is the symmetry constraint of the tensor
product sheaf. -/
theorem braiding_eq_tensorSheafBraiding
    (M N : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    β_ M N = tensorSheafBraiding O hO M N :=
  strictBraiding_eq O hO M N

/-- The tensor product of morphisms of sheaves of modules is the sheafification of the tensor
product of the morphisms of presheaves. -/
theorem tensorHom_eq_sheafify_map
    {X₁ Y₁ X₂ Y₂ : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO)}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    f ⊗ₘ g = (Tensor.sheafification
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).map
      (f.val ⊗ₘ g.val) :=
  strictTensorHom_eq O hO f g

/-- The morphism `M ◁ f` of sheaves of modules is the sheafification of that of presheaves. -/
theorem whiskerLeft_eq_sheafify_map
    (X : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    {Y₁ Y₂ : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)} (f
      : Y₁ ⟶ Y₂) :
    X ◁ f = (Tensor.sheafification
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).map
      (X.val ◁ f.val) := by
  rw [← MonoidalCategory.id_tensorHom, tensorHom_eq_sheafify_map]
  exact congrArg (Tensor.sheafification
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).map
    (MonoidalCategory.id_tensorHom X.val f.val)

/-- The morphism `f ▷ M` of sheaves of modules is the sheafification of that of presheaves. -/
theorem whiskerRight_eq_sheafify_map
    {X₁ X₂ : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)} (f
      : X₁ ⟶ X₂)
    (Y : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    f ▷ Y = (Tensor.sheafification
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).map
      (f.val ▷ Y.val) := by
  rw [← MonoidalCategory.tensorHom_id, tensorHom_eq_sheafify_map]
  exact congrArg (Tensor.sheafification
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).map
    (MonoidalCategory.tensorHom_id f.val Y.val)

/-- The tensor product sheaf of two isomorphisms is their tensor product in the strict monoidal
structure. -/
theorem tensorSheafMapIso_hom_eq
    {M M' N N' : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO)}
    (i : M ≅ M') (j : N ≅ N') :
    (TensorPower.tensorSheafMapIso O hO i j).hom = i.hom ⊗ₘ j.hom :=
  (tensorHom_eq_sheafify_map O hO i.hom j.hom).symm

end Payoff

end Localized

end DCAG.SheafOfModules

end
