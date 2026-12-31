/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/Bridge/Pushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.RingedSpace.DerivedPushforward
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Bridge.Basic

/-!
# The derived pushforward at two models of the derived category

A total right derived functor `RF` of `F` along a localization `L` is determined up to unique
isomorphism by its universal property, so it can be compared across two models of the derived
category by `DCAG.DerivedModel.rightDerivedModelIso`. This file records how that comparison
interacts with the comparison maps `F ⟶ L ⋙ RF`, and specializes it to the derived direct images
`Rf_*` of the library, along the comparison equivalence `DCAG.Perfect.derivedEquivalence` of
two arbitrary models.

## Main results

* `derivedPushforwardModelEquivIso`, `ringedSpaceDerivedPushforwardModelEquivIso`,
  `schemeDerivedPushforwardModelEquivIso`: `Rf_* ⋙ e_Y ≅ e_X ⋙ Rf_*` for the three spellings of
  the derived direct image (ringed spaces, twice, and schemes), at two arbitrary models.

## Implementation notes

Every model is an explicit binder, and no `HasDerivedCategory` instance is installed locally, so
both models can appear in one statement.
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open AlgebraicGeometry RingedSpaceModuleAdjunction
open DCAG.Perfect (derivedEquivalence)

universe u w₁ w₂ w₃ w₄

namespace DCAG.DerivedModel

/-! ### The derived direct image `DCAG.Duality.derivedPushforward` of schemes -/

section Scheme

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  (hX₁ : HasDerivedCategory.{w₁} X.Modules) (hY₁ : HasDerivedCategory.{w₁} Y.Modules)
  (hX₂ : HasDerivedCategory.{w₂} X.Modules) (hY₂ : HasDerivedCategory.{w₂} Y.Modules)

/-- `DCAG.Duality.homotopyPushforward` at two models of `D(𝒪_Y)`. -/
def schemeHomotopyPushforwardModelEquivIso :
    @DCAG.Duality.homotopyPushforward X Y f hY₁ ⋙ (derivedEquivalence hY₁ hY₂).functor ≅
      @DCAG.Duality.homotopyPushforward X Y f hY₂ :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Localization.compUniqFunctor _ _ _)

/-- **`Rf_*` on schemes does not depend on the model.** The derived direct image
`DCAG.Duality.derivedPushforward` along a morphism of schemes, at two arbitrary models of
`D(𝒪_X)` and `D(𝒪_Y)`, commutes with the comparison equivalences. -/
def schemeDerivedPushforwardModelEquivIso :
    @DCAG.Duality.derivedPushforward X Y f hX₁ hY₁ ⋙ (derivedEquivalence hY₁ hY₂).functor ≅
      (derivedEquivalence hX₁ hX₂).functor ⋙ @DCAG.Duality.derivedPushforward X Y f hX₂ hY₂ :=
  rightDerivedModelIso (HomotopyCategory.quasiIso X.Modules (.up ℤ))
    ((@DCAG.Duality.homotopyPushforward X Y f hY₁).totalRightDerivedUnit
      (@DerivedCategory.Qh _ _ _ hX₁) (HomotopyCategory.quasiIso X.Modules (.up ℤ)))
    ((@DCAG.Duality.homotopyPushforward X Y f hY₂).totalRightDerivedUnit
      (@DerivedCategory.Qh _ _ _ hX₂) (HomotopyCategory.quasiIso X.Modules (.up ℤ)))
    (Localization.compUniqFunctor _ _ _) (schemeHomotopyPushforwardModelEquivIso f hY₁ hY₂)

end Scheme

end DCAG.DerivedModel

end
