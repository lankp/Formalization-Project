/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorByBaseModuleUnitSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.TensorByBaseModule

/-!
# The unit under extension of scalars
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u u' v' w₂ u₂ v₂

namespace DCAG.PresheafOfModules.ChangeOfRings

open _root_.PresheafOfModules

variable {C : Type u'} [Category.{v'} C] {R R' : Cᵒᵖ ⥤ RingCat.{u}} (α : R ⟶ R')
  {L : _root_.PresheafOfModules.{u} R ⥤ _root_.PresheafOfModules.{u} R'}
  (adj : L ⊣ _root_.PresheafOfModules.restrictScalars.{u} α)

/-- `unitComparison` takes the image of `1` to `1`. -/
theorem unitComparison_app_unit_app_one (X : Cᵒᵖ) :
    Hom.app (unitComparison α adj) X
        (Hom.app (adj.unit.app (unit R)) X (1 : R.obj X)) = (1 : R'.obj X) := by
  have h := homEquiv_unitComparison α adj
  rw [Adjunction.homEquiv_unit] at h
  have h2 := congrArg (fun φ ↦ Hom.app φ X (1 : R.obj X)) h
  rw [unitToRestrictScalarsUnit_app_one] at h2
  exact h2

end DCAG.PresheafOfModules.ChangeOfRings

namespace DCAG.TensorByBaseModule

open _root_.PresheafOfModules
open DCAG.PresheafOfModules.ChangeOfRings

variable {C : Type u₂} [Category.{v₂} C] (R : Type w₂) [CommRing R]
  (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w₂} RingCat.{w₂})]
  (O : Sheaf J CommRingCat.{w₂})
  (θ : constantRingPresheaf (C := C) R ⟶ O.obj)

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- The isomorphism `O ⊗_R R ≅ O` takes the image of `1` to `1`. -/
theorem changeOfRingsUnitIso_hom_app_unit_app_one (X : Cᵒᵖ) :
    Hom.app (changeOfRingsUnitIso R J O θ).hom X
        (Hom.app ((changeOfRingsAdjunction θ).unit.app
          (unit (ringPresheaf (constantRingPresheaf (C := C) R)))) X
            (1 : (ringPresheaf (constantRingPresheaf (C := C) R)).obj X)) =
      (1 : O.obj.obj X) :=
  unitComparison_app_unit_app_one _ (changeOfRingsAdjunction θ) X

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- The inverse of the isomorphism `O ⊗_R R ≅ O` takes `1` to the image of `1`. -/
theorem changeOfRingsUnitIso_inv_app_one (X : Cᵒᵖ) :
    Hom.app (changeOfRingsUnitIso R J O θ).inv X (1 : O.obj.obj X) =
      Hom.app ((changeOfRingsAdjunction θ).unit.app
        (unit (ringPresheaf (constantRingPresheaf (C := C) R)))) X
          (1 : (ringPresheaf (constantRingPresheaf (C := C) R)).obj X) := by
  refine Eq.trans (congrArg (Hom.app (changeOfRingsUnitIso R J O θ).inv X)
    (changeOfRingsUnitIso_hom_app_unit_app_one R J O θ X)).symm ?_
  exact congrArg (fun φ ↦ Hom.app φ X _) (changeOfRingsUnitIso R J O θ).hom_inv_id

end DCAG.TensorByBaseModule
