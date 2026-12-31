/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentDerivedMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPullbackComparisonCanonical
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Preliminaries.Categories.Monoidal.Reseat
public import Preliminaries.CohomologyOnSites.DerivedTensor.AssociativityGeneral

/-!
# The monoidal category `D_QCoh` of an algebraic space

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleDerivedMonoidal`: the monoidal structure on `D(𝒪_X)`, with the
  derived tensor product and the unit `𝒪_X`.
* `AlgebraicGeometry.Space.quasicoherentDerivedMonoidal`: the monoidal structure on `D_QCoh(𝒪_X)`.
* `AlgebraicGeometry.Space.quasicoherentDerivedExactPairing`: objects of `D_QCoh(𝒪_X)` that are dual
  in `D(𝒪_X)` are dual in `D_QCoh(𝒪_X)`.

## References

* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 08F5](https://stacks.math.columbia.edu/tag/08F5)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CategoryTheory.Pretriangulated.K0

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (X : AlgebraicSpaces B S hS)

/-- The monoidal structure on `D(𝒪_X)`, with the derived tensor product and the unit `𝒪_X`. -/
abbrev smallEtaleDerivedMonoidal :
    MonoidalCategory (DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) :=
  (smallEtaleDerivedTensorProduct B S hS X).monoidal

/-- The tensor product of `smallEtaleDerivedMonoidal` is the derived tensor product. -/
theorem curriedTensor_smallEtaleDerivedMonoidal :
    @curriedTensor _ _ (smallEtaleDerivedMonoidal X) = smallEtaleDerivedTensor B S hS X :=
  rfl

/-- The subcategory `D_QCoh(𝒪_X)` of `D(𝒪_X)` contains `𝒪_X` and is closed under the derived tensor
product. -/
theorem qcohDerived_isMonoidal :
    @ObjectProperty.IsMonoidal _ _ (smallEtaleDerivedMonoidal X) (QcohDerived B S hS X) :=
  let := smallEtaleDerivedMonoidal X
  { prop_unit := (derivedStructureSheaf B S hS X.1 X.2).property
    prop_tensor := fun K L hK hL => qcohDerived_smallEtaleDerivedTensor X K L hK hL }

/-- The tensor product of the monoidal subcategory `D_QCoh(𝒪_X)` is `quasicoherentDerivedTensor`. -/
def quasicoherentDerivedTensorIso :
    letI := smallEtaleDerivedMonoidal X
    haveI := qcohDerived_isMonoidal X
    curriedTensor (QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) ≅
      quasicoherentDerivedTensor B S hS X :=
  letI := smallEtaleDerivedMonoidal X
  haveI := qcohDerived_isMonoidal X
  NatIso.ofComponents (fun K => NatIso.ofComponents (fun L => Iso.refl _) (fun g => by
      ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)) (fun f => by
      ext L; exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The monoidal structure on `D_QCoh(𝒪_X)`, with the derived tensor product and the unit `𝒪_X`. -/
@[instance_reducible]
def quasicoherentDerivedMonoidal :
    MonoidalCategory (QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :=
  letI := smallEtaleDerivedMonoidal X
  haveI := qcohDerived_isMonoidal X
  reseat (quasicoherentDerivedTensorIso X) (U := derivedStructureSheaf B S hS X.1 X.2) (Iso.refl _)

/-- The components of `quasicoherentDerivedTensorIso` are identities. -/
theorem quasicoherentDerivedTensorIso_hom_app_app
    (K L : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :
    letI := smallEtaleDerivedMonoidal X
    haveI := qcohDerived_isMonoidal X
    ((quasicoherentDerivedTensorIso X).hom.app K).app L = 𝟙 _ :=
  rfl

/-- The components of the inverse of `quasicoherentDerivedTensorIso` are identities. -/
theorem quasicoherentDerivedTensorIso_inv_app_app
    (K L : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :
    letI := smallEtaleDerivedMonoidal X
    haveI := qcohDerived_isMonoidal X
    ((quasicoherentDerivedTensorIso X).inv.app K).app L = 𝟙 _ :=
  rfl

/-- The associator of `smallEtaleDerivedMonoidal` is that of the derived tensor product. -/
private theorem smallEtaleDerivedMonoidal_associator_hom
    (K L M : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) :
    (@MonoidalCategoryStruct.associator _ _
      (smallEtaleDerivedMonoidal X).toMonoidalCategoryStruct K L M).hom =
      ((smallEtaleDerivedTensorProduct B S hS X).associatorGeneral K L M).hom :=
  rfl

/-- The associator of `D_QCoh(𝒪_X)` is that of the derived tensor product. -/
theorem quasicoherentDerivedMonoidal_associator_hom_hom
    (K L M : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :
    (@MonoidalCategoryStruct.associator _ _
      (quasicoherentDerivedMonoidal X).toMonoidalCategoryStruct K L M).hom.hom =
      ((smallEtaleDerivedTensorProduct B S hS X).associatorGeneral K.obj L.obj M.obj).hom := by
  let := smallEtaleDerivedMonoidal X
  have := qcohDerived_isMonoidal X
  have h := congrArg (fun g => g.hom) (reseat_associator (quasicoherentDerivedTensorIso X)
    (U := derivedStructureSheaf B S hS X.1 X.2) (Iso.refl _) K L M)
  have hα : (α_ K.obj L.obj M.obj).hom =
      ((smallEtaleDerivedTensorProduct B S hS X).associatorGeneral K.obj L.obj M.obj).hom :=
    smallEtaleDerivedMonoidal_associator_hom X K.obj L.obj M.obj
  refine h.trans ?_
  simp only [reseatIso, Iso.app_hom, Iso.app_inv, quasicoherentDerivedTensorIso_hom_app_app,
    quasicoherentDerivedTensorIso_inv_app_app]
  dsimp only [quasicoherentDerivedTensor, liftBifunctor, curriedTensor_obj_obj,
    ObjectProperty.lift_obj_obj, Functor.comp_obj, ObjectProperty.ι_obj]
  simp only [tensorHom_id, id_whiskerRight, Category.comp_id, ObjectProperty.associator_def,
    ObjectProperty.isoMk_hom, ObjectProperty.tensorObj_obj, whiskerRight_tensor,
    ObjectProperty.isoMk_inv, Category.id_comp, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.lift_obj_obj, Functor.comp_obj, ObjectProperty.ι_obj, ObjectProperty.homMk_hom,
    Iso.inv_hom_id]
  exact hα

/-- Two objects of `D_QCoh(𝒪_X)` that are dual in `D(𝒪_X)` are dual in `D_QCoh(𝒪_X)`. -/
@[instance_reducible]
def quasicoherentDerivedExactPairing (K K' : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (p : @ExactPairing _ _ (smallEtaleDerivedMonoidal X) K.obj K'.obj) :
    @ExactPairing _ _ (quasicoherentDerivedMonoidal X) K K' :=
  letI := smallEtaleDerivedMonoidal X
  haveI := qcohDerived_isMonoidal X
  letI p₁ : ExactPairing K K' :=
    @ExactPairing.ofFullyFaithful _ _ _ _ _ _ (QcohDerived B S hS X).ι _ _ _ K K' p
  @ExactPairing.ofFullyFaithful _ _ _ _ (quasicoherentDerivedMonoidal X)
    (ObjectProperty.fullMonoidalSubcategory _) (𝟭 _)
    (reseatMonoidal (quasicoherentDerivedTensorIso X) (U := derivedStructureSheaf B S hS X.1 X.2)
      (Iso.refl _)) _ _ K K' p₁

end AlgebraicGeometry.Space

end
