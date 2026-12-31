/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/MonoidalSheafTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Reflection
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Preliminaries.Categories.Monoidal.Reseat
public import Preliminaries.ModulesOnSites.Presheaf.Closed
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal

/-!
# The monoidal structure with a given tensor product of sheaves of modules

`DCAG.SheafOfModules.Tensor.sheafTensor` is the sheafification of the tensor product of presheaves
of modules.

## Main definitions

* `SheafOfModules.sheafTensorNatIso`: this tensor product is isomorphic to that of the localized
  monoidal structure.
* `SheafOfModules.monoidalCategorySheafTensor`: the symmetric monoidal structure whose tensor
  product is this one.
* `SheafOfModules.monoidalClosed`, `SheafOfModules.monoidalClosedSheafTensor`: both structures are
  closed.

## Implementation notes

The structures are definitions, not instances, since a sheaf of modules would have two.
-/

@[expose] public section

universe v u w

open CategoryTheory Limits MonoidalCategory Opposite
open Functor.LaxMonoidal Functor.Monoidal

noncomputable section

section TensorCounitNaturality

variable {D E : Type*} [Category* D] [Category* E]
  [MonoidalCategory D] [MonoidalCategory E] (L : D ⥤ E) [L.Monoidal]

private lemma tensorCounit_naturality_right
    {M' N₁' N₂' : D} {M N₁ N₂ : E}
    (eM : L.obj M' ≅ M) (eN₁ : L.obj N₁' ≅ N₁) (eN₂ : L.obj N₂' ≅ N₂)
    (g : N₁ ⟶ N₂) (g' : N₁' ⟶ N₂')
    (hg : g ≫ eN₂.inv = eN₁.inv ≫ L.map g') :
    M ◁ g ≫ (eM.inv ⊗ₘ eN₂.inv) ≫ μ L M' N₂' =
      (eM.inv ⊗ₘ eN₁.inv) ≫ μ L M' N₁' ≫ L.map (M' ◁ g') := by
  simp only [tensorHom_def, Category.assoc, whisker_exchange_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  rw [hg, MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right]

private lemma tensorCounit_naturality_left
    {M₁' M₂' N' : D} {M₁ M₂ N : E}
    (eM₁ : L.obj M₁' ≅ M₁) (eM₂ : L.obj M₂' ≅ M₂) (eN : L.obj N' ≅ N)
    (f : M₁ ⟶ M₂) (f' : M₁' ⟶ M₂')
    (hf : f ≫ eM₂.inv = eM₁.inv ≫ L.map f') :
    f ▷ N ≫ (eM₂.inv ⊗ₘ eN.inv) ≫ μ L M₂' N' =
      (eM₁.inv ⊗ₘ eN.inv) ≫ μ L M₁' N' ≫ L.map (f' ▷ N') := by
  simp only [tensorHom_def, Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc]
  rw [hf, MonoidalCategory.comp_whiskerRight, Category.assoc,
    ← whisker_exchange_assoc, μ_natural_left]

end TensorCounitNaturality

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section Counit

variable (R : Sheaf J RingCat.{w}) [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The counit of the sheafification adjunction for modules, as an isomorphism: the
sheafification of the underlying presheaf of modules of a sheaf of modules is itself. -/
def sheafifyCounitIso (M : SheafOfModules.{w} R) :
    (PresheafOfModules.sheafification.{w} (𝟙 R.obj)).obj ((forget R).obj M) ≅ M :=
  (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit).app M

/-- Naturality of `SheafOfModules.sheafifyCounitIso`. -/
@[reassoc]
lemma sheafifyCounitIso_naturality {M N : SheafOfModules.{w} R} (f : M ⟶ N) :
    (PresheafOfModules.sheafification.{w} (𝟙 R.obj)).map ((forget R).map f) ≫
        (sheafifyCounitIso R N).hom = (sheafifyCounitIso R M).hom ≫ f :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.naturality f

end Counit

section FreeSections

variable (R : Sheaf J CommRingCat.{w}) [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

attribute [local instance] monoidalCategory

/-- The isomorphism between the sheafification of the presheaf of modules of `ℱ` and `ℱ`, for the
ring sheaf of `Tensor.ringSheaf R`. -/
def counitIso (M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    (PresheafOfModules.sheafification
        (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
        (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
        (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).obj
      ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj M) ≅ M :=
  sheafifyCounitIso (DCAG.SheafOfModules.Tensor.ringSheaf R) M

/-- Naturality of `SheafOfModules.counitIso`. -/
@[reassoc]
lemma counitIso_naturality {M N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf
  R)}
    (f : M ⟶ N) :
    (PresheafOfModules.sheafification
        (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
        (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
        (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).map ((forget
      (DCAG.SheafOfModules.Tensor.ringSheaf R)).map f) ≫
        (counitIso R N).hom = (counitIso R M).hom ≫ f :=
  sheafifyCounitIso_naturality (DCAG.SheafOfModules.Tensor.ringSheaf R) f

/-- Naturality of the inverse of `SheafOfModules.counitIso`. -/
@[reassoc]
lemma comp_counitIso_inv {M N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)}
    (f : M ⟶ N) :
    f ≫ (counitIso R N).inv = (counitIso R M).inv ≫ (PresheafOfModules.sheafification
        (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
        (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
        (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).map
      ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).map f) := by
  rw [Iso.comp_inv_eq, Category.assoc, counitIso_naturality, Iso.inv_hom_id_assoc]

/-- The tensor product of `Mod(O)` is the sheafified presheaf tensor product. -/
def sheafTensorIso (M N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    M ⊗ N ≅ (PresheafOfModules.sheafification
        (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
        (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
        (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).obj
      ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj M ⊗
        (forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj N) :=
  (tensorIso (counitIso R M) (counitIso R N)).symm ≪≫ μIso (PresheafOfModules.sheafification
      (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
      (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
      (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)) _ _

/-- Naturality of `SheafOfModules.sheafTensorIso` in the second variable. -/
lemma sheafTensorIso_naturality_right
    (M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R))
    {N₁ N₂ : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)} (g : N₁ ⟶ N₂) :
    M ◁ g ≫ (sheafTensorIso R M N₂).hom =
      (sheafTensorIso R M N₁).hom ≫ (PresheafOfModules.sheafification
          (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
          (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
          (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).map
        ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj M ◁
          (forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).map g) := by
  simpa only [sheafTensorIso, Iso.trans_hom, Iso.symm_hom, tensorIso_inv, μIso_hom,
    Category.assoc] using
    tensorCounit_naturality_right (PresheafOfModules.sheafification.{w}
      (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
      (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj))
      (counitIso R M) (counitIso R N₁) (counitIso R N₂) g
      ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).map g) (comp_counitIso_inv R g)

/-- Naturality of `SheafOfModules.sheafTensorIso` in the first variable. -/
lemma sheafTensorIso_naturality_left
    {M₁ M₂ : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)} (f : M₁ ⟶ M₂)
    (N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    f ▷ N ≫ (sheafTensorIso R M₂ N).hom =
      (sheafTensorIso R M₁ N).hom ≫ (PresheafOfModules.sheafification
          (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
          (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
          (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).map
        ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).map f ▷
          (forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj N) := by
  simpa only [sheafTensorIso, Iso.trans_hom, Iso.symm_hom, tensorIso_inv, μIso_hom,
    Category.assoc] using
    tensorCounit_naturality_left (PresheafOfModules.sheafification.{w}
      (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
      (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj))
      (counitIso R M₁) (counitIso R M₂) (counitIso R N) f
      ((forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).map f) (comp_counitIso_inv R f)

/-- The functor `ℱ ⊗ -` is Mathlib's sheafification of the tensor product of presheaves of modules
with `ℱ`. -/
def sheafTensorIsoAppSheafification
    (M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    (curriedTensor (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R))).obj M ≅
      (forget (DCAG.SheafOfModules.Tensor.ringSheaf R) ⋙
        PresheafOfModules.tensorBifunctor R.obj ⋙
          (Functor.whiskeringLeft _ _ _).obj (forget (DCAG.SheafOfModules.Tensor.ringSheaf R)) ⋙
            (Functor.whiskeringRight _ _ _).obj (PresheafOfModules.sheafification
              (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
              (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
              (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj))).obj M :=
  NatIso.ofComponents (sheafTensorIso R M) (sheafTensorIso_naturality_right R M)

/-- The tensor product of `Mod(O)` is `DCAG.SheafOfModules.Tensor.sheafTensor R`, as bifunctors. -/
def sheafTensorNatIso :
    curriedTensor (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) ≅
      DCAG.SheafOfModules.Tensor.sheafTensor R :=
  NatIso.ofComponents (sheafTensorIsoAppSheafification R)
      (fun f ↦ NatTrans.ext (funext fun N ↦ sheafTensorIso_naturality_left R f N)) ≪≫
    Functor.isoWhiskerLeft (forget (DCAG.SheafOfModules.Tensor.ringSheaf R))
      (Functor.isoWhiskerLeft (PresheafOfModules.tensorBifunctor R.obj)
        (Functor.isoWhiskerLeft
          ((Functor.whiskeringLeft _ _ _).obj (forget (DCAG.SheafOfModules.Tensor.ringSheaf R)))
          ((Functor.whiskeringRight _ _ _).mapIso
            (DCAG.SheafOfModules.Tensor.sheafificationIso R))))

/-- The component of `SheafOfModules.sheafTensorNatIso` at `(ℱ, 𝒢)`:
`SheafOfModules.sheafTensorIso` followed by the inverse of
`DCAG.SheafOfModules.Tensor.sheafTensorObjIso`. -/
lemma sheafTensorNatIso_hom_app_app
    (M N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    ((sheafTensorNatIso R).hom.app M).app N =
      (sheafTensorIso R M N).hom ≫ (DCAG.SheafOfModules.Tensor.sheafTensorObjIso R M N).inv :=
  rfl

/-- `ℱ ⊗ -` is `(DCAG.SheafOfModules.Tensor.sheafTensor R).obj ℱ`. -/
def sheafTensorIsoApp (M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    (curriedTensor (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R))).obj M ≅
      (DCAG.SheafOfModules.Tensor.sheafTensor R).obj M :=
  (sheafTensorNatIso R).app M

/-- The unit of `Mod(O)` is the structure sheaf, viewed as a sheaf of modules over itself. -/
def unitIso :
    𝟙_ (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) ≅
      unit (DCAG.SheafOfModules.Tensor.ringSheaf R) :=
  counitIso R (unit (DCAG.SheafOfModules.Tensor.ringSheaf R))

variable [HasBinaryBiproducts
    (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R))] in
/-- The localized tensor product of `Mod(O)` is bilinear on morphisms: it is isomorphic to
`DCAG.SheafOfModules.Tensor.sheafTensor R`, which is additive in each variable. -/
instance monoidalPreadditiveRingSheaf :
    MonoidalPreadditive (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) where
  whiskerLeft_zero {_ _ _} := by
    rw [reseat_whiskerLeft' (sheafTensorNatIso R), Functor.map_zero]
    simp only [comp_zero, zero_comp]
  zero_whiskerRight {_ _ _} := by
    rw [reseat_whiskerRight' (sheafTensorNatIso R), Functor.map_zero]
    simp only [NatTrans.app_zero, comp_zero, zero_comp]
  whiskerLeft_add f g := by
    rw [reseat_whiskerLeft' (sheafTensorNatIso R), reseat_whiskerLeft' (sheafTensorNatIso R),
      reseat_whiskerLeft' (sheafTensorNatIso R), Functor.map_add]
    simp only [Preadditive.comp_add, Preadditive.add_comp]
  add_whiskerRight f g := by
    rw [reseat_whiskerRight' (sheafTensorNatIso R), reseat_whiskerRight' (sheafTensorNatIso R),
      reseat_whiskerRight' (sheafTensorNatIso R), Functor.map_add]
    simp only [Preadditive.comp_add, Preadditive.add_comp, NatTrans.app_add]

/-- The monoidal structure on `Mod(O)` whose tensor product is
`DCAG.SheafOfModules.Tensor.sheafTensor R` and whose unit is `SheafOfModules.unit`. -/
@[instance_reducible]
def monoidalCategorySheafTensor :
    MonoidalCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :=
  reseat (sheafTensorNatIso R) (unitIso R)

/-- The tensor product of `monoidalCategorySheafTensor` is
  `DCAG.SheafOfModules.Tensor.sheafTensor R`. -/
lemma curriedTensor_sheafTensor :
    @curriedTensor _ _ (monoidalCategorySheafTensor R) = DCAG.SheafOfModules.Tensor.sheafTensor R
      :=
  curriedTensor_reseat _ _

/-- The unit of `monoidalCategorySheafTensor` is `SheafOfModules.unit`. -/
lemma tensorUnit_sheafTensor :
    @tensorUnit _ _ (monoidalCategorySheafTensor R).toMonoidalCategoryStruct =
      unit (DCAG.SheafOfModules.Tensor.ringSheaf R) :=
  tensorUnit_reseat _ _

/-- The symmetry of the monoidal structure `monoidalCategorySheafTensor`. -/
@[instance_reducible]
def symmetricCategorySheafTensor :
    @SymmetricCategory _ _ (monoidalCategorySheafTensor R) :=
  letI := symmetricCategory R
  reseatSymmetric (sheafTensorNatIso R) (unitIso R)

variable [HasBinaryBiproducts
    (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R))] in
/-- The tensor product of `monoidalCategorySheafTensor` is bilinear on morphisms. -/
lemma monoidalPreadditiveSheafTensor :
    @MonoidalPreadditive _ _ _ (monoidalCategorySheafTensor R) :=
  reseatMonoidalPreadditive (sheafTensorNatIso R) (unitIso R)

end FreeSections

section Closed

variable (R : Sheaf J CommRingCat.{max u v w})
  [HasWeakSheafify J AddCommGrpCat.{max u v w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v w}]

attribute [local instance] monoidalCategory

/-- The forgetful functor from sheaves of modules to presheaves of modules is fully faithful:
the counit of the sheafification adjunction is an isomorphism. -/
def fullyFaithfulForgetCompRestrictScalars :
    (forget.{max u v w} (DCAG.SheafOfModules.Tensor.ringSheaf R) ⋙
      PresheafOfModules.restrictScalars.{max u v w}
        (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).FullyFaithful :=
  (PresheafOfModules.sheafificationAdjunction
    (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).fullyFaithfulROfIsIsoCounit

/-- The forgetful functor from sheaves of modules to presheaves of modules is faithful. -/
lemma faithful_forgetCompRestrictScalars :
    (forget.{max u v w} (DCAG.SheafOfModules.Tensor.ringSheaf R) ⋙
      PresheafOfModules.restrictScalars.{max u v w}
        (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).Faithful :=
  (fullyFaithfulForgetCompRestrictScalars R).faithful

/-- The forgetful functor from sheaves of modules to presheaves of modules is full. -/
lemma full_forgetCompRestrictScalars :
    (forget.{max u v w} (DCAG.SheafOfModules.Tensor.ringSheaf R) ⋙
      PresheafOfModules.restrictScalars.{max u v w}
        (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).Full :=
  (fullyFaithfulForgetCompRestrictScalars R).full

attribute [local instance] faithful_forgetCompRestrictScalars full_forgetCompRestrictScalars
  symmetricCategory

/-- The monoidal category of sheaves of modules is closed. -/
@[instance_reducible]
def monoidalClosed :
    MonoidalClosed (SheafOfModules.{max u v w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :=
  letI : MonoidalClosed (PresheafOfModules.{max u v w}
      (DCAG.SheafOfModules.Tensor.ringSheaf R).obj) :=
    PresheafOfModules.monoidalClosed (R₀ := R.obj)
  Monoidal.Reflective.monoidalClosed
    (PresheafOfModules.sheafificationAdjunction (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj))

attribute [local instance] monoidalClosed symmetricCategory

/-- `ℱ ⊗_O -` commutes with colimits: it is a left adjoint, `Mod(O)` being monoidal closed. -/
instance preservesColimitsOfSize_sheafTensor_obj {K : Type*} [Category K]
    (M : SheafOfModules.{max u v w} (DCAG.SheafOfModules.Tensor.ringSheaf R))
    (F : K ⥤ SheafOfModules.{max u v w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    PreservesColimit F ((DCAG.SheafOfModules.Tensor.sheafTensor R).obj M) :=
  reseatPreservesColimit_tensorLeft (sheafTensorNatIso R) F M

/-- `- ⊗_O 𝒢` commutes with colimits, by symmetry. -/
instance preservesColimitsOfSize_sheafTensor_flip_obj {K : Type*} [Category K]
    (N : SheafOfModules.{max u v w} (DCAG.SheafOfModules.Tensor.ringSheaf R))
    (F : K ⥤ SheafOfModules.{max u v w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    PreservesColimit F ((DCAG.SheafOfModules.Tensor.sheafTensor R).flip.obj N) :=
  letI : PreservesColimit F (tensorRight N) :=
    preservesColimit_of_natIso _ (BraidedCategory.tensorLeftIsoTensorRight N)
  reseatPreservesColimit_tensorRight (sheafTensorNatIso R) F N

/-- The monoidal structure `monoidalCategorySheafTensor` is closed. -/
@[instance_reducible]
def monoidalClosedSheafTensor :
    @MonoidalClosed _ _ (monoidalCategorySheafTensor R) :=
  reseatClosed (sheafTensorNatIso R) (unitIso R)

end Closed

section TensorRightColimits

/-! The instance below is stated at the sections universe `max u v` of the two site universes,
not at the `max u v w` of the `Closed` section: as a global instance it is matched against
modules whose universe is already a single level `u`, where a free `w` would leave
`max u u ?w =?= u` unsolved and send instance search after sheafification hypotheses at an
unknown universe. -/

variable (R : Sheaf J CommRingCat.{max u v})
  [HasWeakSheafify J AddCommGrpCat.{max u v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]

/-- The functor `- ⊗ 𝒢` preserves colimits, for the monoidal structure
`monoidalCategorySheafTensor`. -/
instance preservesColimit_tensorRight_sheafTensor {K : Type*} [Category K]
    (F : K ⥤ SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R))
    (N : SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    PreservesColimit F (@tensorRight _ _ (monoidalCategorySheafTensor R) N) :=
  letI := monoidalCategorySheafTensor R
  letI := symmetricCategorySheafTensor R
  letI := monoidalClosedSheafTensor.{v, u, u} R
  preservesColimit_of_natIso _ (BraidedCategory.tensorLeftIsoTensorRight N)

end TensorRightColimits

end SheafOfModules

end

end
