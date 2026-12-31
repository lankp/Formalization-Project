/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionRingProjTheta/PowerCompareAgreement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.CoherentMulSections
public import SchemeTheory.ConstructionsOfSchemes.ModuleTwistIso.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionRingProjTheta.SectionRingComparison

/-!
# Two isomorphisms between the tensor powers of an invertible module agree

## Main results

* `DCAG.SectionRingProjTheta.powIso_eq_tensorPowerCompare`: the isomorphisms `powIso` and
  `tensorPowerCompare` between `MonoidalCategory.tensorPow L n` and `tensorPower 𝒪 h𝒪 L n` are
  equal.
* `DCAG.SheafOfModules.Invertible.tensorIso_eq_tensorObjIso`: the isomorphisms `tensorIso` and
  `tensorObjIso` from the monoidal tensor product to the tensor product sheaf are equal.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public noncomputable section

open CategoryTheory Category MonoidalCategory Limits Opposite
open DCAG.SheafOfModules.TensorSheafification

universe v u w

namespace DCAG.Monoidal

/-- The composite of the whiskerings of two isomorphisms, with an identity between them, is the
whiskering of the composite. -/
theorem whiskerRightIso_trans_tensorIso_refl {D : Type u} [Category.{v} D] [MonoidalCategory D]
    {A B E T : D} (a : A ≅ B) (b : B ≅ E) (G : D) (X : E ⊗ G ≅ T) :
    whiskerRightIso a G ≪≫ (Iso.refl (B ⊗ G)).symm ≪≫ tensorIso b (Iso.refl G) ≪≫ X
      = whiskerRightIso (a ≪≫ b) G ≪≫ X :=
  Iso.ext <| by simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_inv, whiskerRightIso_hom,
    tensorIso_hom, Iso.refl_hom, tensorHom_id, Category.id_comp, Category.assoc, comp_whiskerRight]

end DCAG.Monoidal

namespace DCAG.SheafOfModules.Invertible

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.braidedCategory

/-- The isomorphisms `tensorIso` and `tensorObjIso` from the monoidal tensor product to the tensor
product sheaf are equal. -/
theorem tensorIso_eq_tensorObjIso (F G : SheafOfModules.{w} (structureSheaf 𝒪 h𝒪)) :
    AlgebraicGeometry.SheafOfModules.tensorIso 𝒪 h𝒪 F G
      = DCAG.SheafOfModules.tensorObjIso 𝒪 h𝒪 F G :=
  Iso.ext <| by
    rw [DCAG.SheafOfModules.tensorObjIso_def,
      DCAG.SheafOfModules.Tensor.sheafificationIso_eq_eqToIso]
    rfl

variable (L : SheafOfModules.{w} (structureSheaf 𝒪 h𝒪))
  [DCAG.SheafOfModules.IsInvertible 𝒪 h𝒪 L]

open DCAG.SheafOfModules.TensorPower (tensorPower)

/-- The isomorphism `tensorPowerCompare` in degree `k + 1` is that in degree `k`, tensored with `L`,
followed by the isomorphism `L ^ k ⊗ L ≅ L ^ (k + 1)`. -/
theorem tensorPowerCompare_succ (k : ℕ) :
    tensorPowerCompare 𝒪 h𝒪 L (k + 1)
      = whiskerRightIso (tensorPowerCompare 𝒪 h𝒪 L k) L ≪≫
          DCAG.SheafOfModules.tensorObjIso 𝒪 h𝒪
            (DCAG.SheafOfModules.TensorPower.tensorPower 𝒪 h𝒪 L (k : ℤ)) L ≪≫
          DCAG.SheafOfModules.TensorPower.tensorPowerSuccIso 𝒪 h𝒪 L (k : ℤ) :=
  @DCAG.Monoidal.whiskerRightIso_trans_tensorIso_refl _ _
    (DCAG.SheafOfModules.monoidalCategory 𝒪 h𝒪) _ _ _ _
    (natTensorPowUnitShift 𝒪 h𝒪 L k) (natTensorPowCompare 𝒪 h𝒪 L k) L
    (DCAG.SheafOfModules.tensorObjIso 𝒪 h𝒪
      (DCAG.SheafOfModules.TensorPower.tensorPower 𝒪 h𝒪 L (k : ℤ)) L ≪≫
      DCAG.SheafOfModules.TensorPower.tensorPowerSuccIso 𝒪 h𝒪 L (k : ℤ))

end DCAG.SheafOfModules.Invertible

namespace DCAG.SectionRingProjTheta

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.braidedCategory

variable (L : SheafOfModules.{w} (structureSheaf 𝒪 h𝒪))
  [DCAG.SheafOfModules.IsInvertible 𝒪 h𝒪 L]

open AlgebraicGeometry.SheafOfModules (tensorIso)
open DCAG.SheafOfModules.TensorPower (tensorPower)

/-- The isomorphism `powIso` in degree `k + 1` is that in degree `k`, tensored with `L`, followed by
the isomorphism `L ^ k ⊗ L ≅ L ^ (k + 1)`. -/
theorem powIso_succ (k : ℕ) :
    powIso 𝒪 h𝒪 L (k + 1)
      = whiskerRightIso (powIso 𝒪 h𝒪 L k) L ≪≫
          tensorIso 𝒪 h𝒪 (tensorPower 𝒪 h𝒪 L (k : ℤ)) L ≪≫
          DCAG.SheafOfModules.TensorPower.tensorPowerSuccIso 𝒪 h𝒪 L (k : ℤ) := rfl

/-- The isomorphisms `powIso` and `tensorPowerCompare` are equal. -/
theorem powIso_eq_tensorPowerCompare : ∀ n : ℕ,
    powIso 𝒪 h𝒪 L n = DCAG.SheafOfModules.Invertible.tensorPowerCompare 𝒪 h𝒪 L n
  | 0 => rfl
  | n + 1 => by
      rw [powIso_succ, DCAG.SheafOfModules.Invertible.tensorPowerCompare_succ,
        powIso_eq_tensorPowerCompare n,
        DCAG.SheafOfModules.Invertible.tensorIso_eq_tensorObjIso]

end DCAG.SectionRingProjTheta
