/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/Bridge/Pullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.TwistedInverseImage.QuasiCoherentPullback
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Bridge.Basic
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import Preliminaries.CohomologyOfSheaves.RingedSpace.DerivedPushforward
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonTransport

/-!
# The derived pullback commutes with the comparison of two models of the derived category

Let `f : (X, 𝒪_X) ⟶ (Y, 𝒪_Y)` be a morphism of ringed spaces. The derived pullback
`Lf^* : D(𝒪_Y) ⥤ D(𝒪_X)` is defined at any choice of models of `D(𝒪_X)` and of `D(𝒪_Y)`. For two
such choices on each side, the comparison equivalences `DCAG.Perfect.derivedEquivalence`
intertwine the two derived pullbacks, compatibly with the comparisons `Lf^* ⟶ f^*`; in particular
invertibility of a morphism `Lf^* φ`, vanishing of an object `Lf^* K`, and invertibility of the
comparison `Lf^* K ⟶ f^* K` do not depend on the models.

## Main definitions

* `DCAG.DerivedModel.derivedPullbackModelEquivIso`: `Lf^* ⋙ e_X ≅ e_Y ⋙ Lf^*` for two
  arbitrary pairs of models, `e` being `DCAG.Perfect.derivedEquivalence`.
* `DCAG.DerivedModel.derivedPullbackStandardModelEquivIso` and
  `DCAG.DerivedModel.schemeDerivedPullbackStandardModelEquivIso`: the comparison of the
  standard model with the locally small one, for ringed spaces and for schemes.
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
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u v w₁ w₂ w₃ w₄

namespace DCAG.DerivedModel

/-! ### The derived pullback of a morphism of ringed spaces at two pairs of models -/

section RingedSpaces

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  (hX₁ : HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing X)))
  (hX₂ : HasDerivedCategory.{w₂} (SheafOfModules.{u} (structureSheafRing X)))
  (hY₁ : HasDerivedCategory.{w₃} (SheafOfModules.{u} (structureSheafRing Y)))
  (hY₂ : HasDerivedCategory.{w₄} (SheafOfModules.{u} (structureSheafRing Y)))

/-- **The derived pullback at two pairs of models.** For a morphism of ringed spaces `f`, the
comparison equivalences of the models of `D(𝒪_X)` and of `D(𝒪_Y)` intertwine the two derived
pullbacks `Lf^*`. -/
def derivedPullbackModelEquivIso :
    @derivedPullback X Y f hX₁ hY₁ inferInstance ⋙ (Perfect.derivedEquivalence hX₁ hX₂).functor ≅
      (Perfect.derivedEquivalence hY₁ hY₂).functor ⋙ @derivedPullback X Y f hX₂ hY₂ inferInstance :=
  leftDerivedModelIso
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ))
    (@derivedPullbackComparison X Y f hX₁ hY₁ inferInstance)
    (@derivedPullbackComparison X Y f hX₂ hY₂ inferInstance)
    (Localization.compUniqFunctor _ _ _)
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Localization.compUniqFunctor _ _ _))

end RingedSpaces

/-- **The derived pullback of a morphism of schemes at the standard and at the locally small
model**, the latter being `DCAG.Duality.derivedPullback`, compared through
`AlgebraicGeometry.Scheme.Modules.derivedModelEquiv`. -/
abbrev schemeDerivedPullbackStandardModelEquivIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    @derivedPullback X.toRingedSpace Y.toRingedSpace f.toLRSHom.toShHom
          (HasDerivedCategory.standard _) (HasDerivedCategory.standard _) inferInstance ⋙
        (Scheme.Modules.derivedModelEquiv X).functor ≅
      (Scheme.Modules.derivedModelEquiv Y).functor ⋙ DCAG.Duality.derivedPullback f :=
  derivedPullbackModelEquivIso f.toLRSHom.toShHom _ _ _ _

end DCAG.DerivedModel

end
