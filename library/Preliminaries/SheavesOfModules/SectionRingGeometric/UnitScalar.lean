/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionRingGeometric/UnitScalar.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.SectionRingGeometric.GlobalSections

/-!
# Endomorphisms of the structure sheaf

## Main definitions

* `DCAG.SectionRingGeometric.unitComparison`: the unit object of the tensor product is isomorphic to
  the structure sheaf.
* `DCAG.SectionRingGeometric.unitScalar`: the global function of an endomorphism of the unit object:
  its value at `1`.
* `DCAG.SectionRingGeometric.unitScalarAddEquiv`: the endomorphisms of the unit object are the
  global functions, as a group.

## Main results

* `DCAG.SectionRingGeometric.unitScalar_comp`: the function of a composition is the product of the
  functions.
-/

@[expose] public noncomputable section

open CategoryTheory Category MonoidalCategory Limits Opposite TopologicalSpace
open AlgebraicGeometry
open DCAG.SheafOfModules.TensorSheafification

universe u

namespace DCAG.SectionRingGeometric

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory

variable (X : Scheme.{u})

/-- The structure sheaf as a module. -/
abbrev unitModule : X.Modules := _root_.SheafOfModules.unit X.ringCatSheaf

/-- The unit object of the tensor product is isomorphic to the structure sheaf. -/
def unitComparison : 𝟙_ X.Modules ≅ unitModule X :=
  _root_.AlgebraicGeometry.SheafOfModules.unitIso X.presheaf
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X)

/-- The section `1` of the structure sheaf. -/
def unitOne : Γ(unitModule X, ⊤) := (1 : Γ(X, ⊤))

/-- A global function as a section of the structure sheaf. -/
def unitSec (c : Γ(X, ⊤)) : Γ(unitModule X, ⊤) := c

/-- The product `c • 1` is `c`. -/
theorem smul_unitOne (c : Γ(X, ⊤)) : c • unitOne X = unitSec X c :=
  mul_one c

/-- The global function of an endomorphism of the unit object: its value at `1`. -/
def unitScalar (b : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules) : Γ(X, ⊤) :=
  ((unitComparison X).inv ≫ b ≫ (unitComparison X).hom).app ⊤ (unitOne X)

/-- The function `unitScalar X b` is the value of `b` at `1`. -/
theorem unitSec_unitScalar (b : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules) :
    unitSec X (unitScalar X b)
      = ((unitComparison X).inv ≫ b ≫ (unitComparison X).hom).app ⊤ (unitOne X) :=
  rfl

/-- The endomorphisms of the unit object are the global functions. -/
def unitScalarEquiv : (𝟙_ X.Modules ⟶ 𝟙_ X.Modules) ≃ Γ(X, ⊤) :=
  ((unitComparison X).homCongr (unitComparison X)).trans
    ((unitModule X).unitHomEquiv.trans (sectionsEquivObj isTerminalTop (unitModule X).val))

/-- The bijection `unitScalarEquiv` is `unitScalar`. -/
@[simp] theorem unitScalarEquiv_apply (b : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules) :
    unitScalarEquiv X b = unitScalar X b :=
  rfl

/-- The global section of a morphism from the unit object is its value at `1`. -/
theorem schemeGlobalSectionsAddEquiv_apply (F : X.Modules) (f : 𝟙_ X.Modules ⟶ F) :
    schemeGlobalSectionsAddEquiv X F f = ((unitComparison X).inv ≫ f).app ⊤ (unitOne X) :=
  rfl

/-- The value of `b ≫ g` at `1` is the product of `unitScalar X b` with the value of `g` at `1`. -/
private theorem inv_comp_app_unitOne {G : X.Modules} (b : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules)
    (g : 𝟙_ X.Modules ⟶ G) :
    ((unitComparison X).inv ≫ b ≫ g).app ⊤ (unitOne X)
      = unitScalar X b • ((unitComparison X).inv ≫ g).app ⊤ (unitOne X) := by
  rw [show (unitComparison X).inv ≫ b ≫ g = ((unitComparison X).inv ≫ b ≫ (unitComparison X).hom)
      ≫ ((unitComparison X).inv ≫ g) by simp, Scheme.Modules.Hom.comp_app,
    CategoryTheory.comp_apply, ← unitSec_unitScalar, ← smul_unitOne,
    Scheme.Modules.Hom.app_smul]

/-- The function of a sum is the sum of the functions. -/
theorem unitScalar_add (b c : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules) :
    unitScalar X (b + c) = unitScalar X b + unitScalar X c := by
  have hsplit : (unitComparison X).inv ≫ (b + c) ≫ (unitComparison X).hom
      = ((unitComparison X).inv ≫ b ≫ (unitComparison X).hom)
        + ((unitComparison X).inv ≫ c ≫ (unitComparison X).hom) := by
    rw [Preadditive.add_comp, Preadditive.comp_add]
  have h : unitSec X (unitScalar X (b + c))
      = unitSec X (unitScalar X b) + unitSec X (unitScalar X c) := by
    rw [unitSec_unitScalar, unitSec_unitScalar, unitSec_unitScalar, hsplit,
      Scheme.Modules.Hom.add_app]
    rfl
  exact h

/-- The endomorphisms of the unit object are the global functions, as a group. -/
def unitScalarAddEquiv : (𝟙_ X.Modules ⟶ 𝟙_ X.Modules) ≃+ Γ(X, ⊤) where
  toEquiv := unitScalarEquiv X
  map_add' := unitScalar_add X

/-- The isomorphism `unitScalarAddEquiv` is `unitScalar`. -/
@[simp] theorem unitScalarAddEquiv_apply (b : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules) :
    unitScalarAddEquiv X b = unitScalar X b :=
  rfl

/-- The function of the identity is `1`. -/
@[simp] theorem unitScalar_id : unitScalar X (𝟙 (𝟙_ X.Modules)) = 1 := by
  have h : (unitComparison X).inv ≫ 𝟙 (𝟙_ X.Modules) ≫ (unitComparison X).hom
      = 𝟙 (unitModule X) := by
    simp
  exact congrArg (fun q ↦ q.app ⊤ (unitOne X)) h

/-- The function of a composition is the product of the functions. -/
theorem unitScalar_comp (b c : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules) :
    unitScalar X (b ≫ c) = unitScalar X b * unitScalar X c := by
  have hmul : unitSec X (unitScalar X b * unitScalar X c)
      = unitScalar X b • unitSec X (unitScalar X c) :=
    rfl
  have h : unitSec X (unitScalar X (b ≫ c))
      = unitSec X (unitScalar X b * unitScalar X c) := by
    rw [unitSec_unitScalar, Category.assoc, inv_comp_app_unitOne, hmul, unitSec_unitScalar]
  exact h

end DCAG.SectionRingGeometric

end
