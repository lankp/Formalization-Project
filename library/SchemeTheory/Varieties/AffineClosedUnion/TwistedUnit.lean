/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineClosedUnion/TwistedUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Varieties.AmpleReducedDimensionOne.ExtensionByZero
public import SchemeTheory.Varieties.PicardBaseChange.MulIsomorphism

/-!
# The structure sheaf under a morphism of ringed spaces

Let `f : Z ⟶ X` be a morphism of ringed spaces.

## Main definitions

* `DCAG.AffineProjectionFormula.structureModule`: the structure sheaf as a sheaf of modules over
  itself.
* `DCAG.AffineProjectionFormula.pullbackStructureComparison`: the canonical map `f^*𝒪_X ⟶ 𝒪_Z`.
* `DCAG.AffineProjectionFormula.unitToPushforwardStructure`: the canonical map `𝒪_X ⟶ f_*𝒪_Z`.

## Main results

* `DCAG.AffineProjectionFormula.unitToPushforwardStructure_eq`: the second map is the unit of
  `f^* ⊣ f_*`, followed by the direct image of the first.
* `DCAG.AffineProjectionFormula.pullbackStructureComparison_pullbackUnit`: the first map carries the
  inverse image of a section to its image under `f^♯`.

## Implementation notes

The maps are Mathlib's, with their types stated over `DCAG.RingedSpace.structureRingSheaf`, which is
reducible and carries the instances that the tensor product needs.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

attribute [local implicit_reducible] TopCat.Sheaf CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf TopCat.Presheaf.IsSheaf PresheafOfModules.tensorObj
  DCAG.SheafOfModules.Tensor.ringSheaf

open CategoryTheory AlgebraicGeometry TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.RingedSpace
open PresheafOfModules (Hom)
open scoped TensorProduct
open scoped CategoryTheory.Prod

universe u

namespace DCAG.AffineProjectionFormula

/-- The structure sheaf of a ringed space as a sheaf of modules over itself. -/
abbrev structureModule (W : RingedSpace.{u, u}) : SheafOfModules.{u} (structureRingSheaf W) :=
  SheafOfModules.unit (structureRingSheaf W)

section RingedSpace

variable {X Z : RingedSpace.{u, u}} (f : Z ⟶ X)

/-- The canonical map `f^*𝒪_X ⟶ 𝒪_Z` for a morphism of ringed spaces: Mathlib's
`SheafOfModules.pullbackObjUnitToUnit`, which is the adjoint transpose of `𝒪_X ⟶ f_*𝒪_Z`. -/
def pullbackStructureComparison :
    (pullbackFunctor f).obj (structureModule X) ⟶ structureModule Z :=
  SheafOfModules.pullbackObjUnitToUnit.{u} (structureSheafHom f)

/-- The canonical map `𝒪_X ⟶ f_*𝒪_Z` for a morphism of ringed spaces: Mathlib's
`SheafOfModules.unitToPushforwardObjUnit`, with its type declared at the
`DCAG.RingedSpace.structureRingSheaf` spelling. -/
def unitToPushforwardStructure :
    structureModule X ⟶ (pushforwardFunctor f).obj (structureModule Z) :=
  SheafOfModules.unitToPushforwardObjUnit (structureSheafHom f)

/-- The canonical `𝒪_X ⟶ f_*𝒪_Z` factors through the unit of `f^* ⊣ f_*`, because Mathlib
defines `f^*𝒪_X ⟶ 𝒪_Z` as its adjoint transpose. -/
theorem unitToPushforwardStructure_eq :
    unitToPushforwardStructure f = (pullbackAdjunction f).unit.app (structureModule X) ≫
        (pushforwardFunctor f).map (pullbackStructureComparison f) :=
  (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      (structureSheafHom f)).symm.trans (Adjunction.homEquiv_unit ..)

/-- **`f^*𝒪_X ⟶ 𝒪_Z` carries a pulled-back section to the image of the section under `f^♯`.**
This is the section-level content of Mathlib's `unitToPushforwardObjUnit_val_app_apply`, read
through the factorisation above. -/
theorem pullbackStructureComparison_pullbackUnit (U : (Opens X.carrier)ᵒᵖ)
    (a : ToType ((structureModule X).val.obj U)) :
    Hom.app (pullbackStructureComparison f).val ((opensMap f).op.obj U)
        (pullbackUnit f (structureModule X) U a) =
      DCAG.SheafOfModules.toUnit _ (sharp f U a) :=
  (PresheafOfModules.hom_congr_apply
    (congrArg (fun g : _ ⟶ _ => SheafOfModules.Hom.val g)
      (unitToPushforwardStructure_eq f)) U a).symm.trans
    (SheafOfModules.unitToPushforwardObjUnit_val_app_apply (structureSheafHom f) a)

end RingedSpace

end DCAG.AffineProjectionFormula

end
