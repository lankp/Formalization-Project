/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/Bridge/Pullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.TwistedInverseImage.QuasiCoherentPullback
public import Preliminaries.CohomologyOfSheaves.RingedSpace.DerivedPushforward
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Preliminaries.ModulesOnSites.Sheaf.UngradedAlgebras
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Bridge.Basic
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelEquivalence

/-!
# The derived pullback in two models of the derived category

For a morphism of ringed spaces the derived pullbacks in two models of the derived categories
correspond to each other under the equivalences `DCAG.Perfect.derivedEquivalence`.

## Main definitions

* `DCAG.DerivedModel.derivedPullbackModelEquivIso`: the isomorphism for a morphism of ringed spaces.
* `DCAG.DerivedModel.schemeDerivedPullbackStandardModelEquivIso`: its case of a morphism of schemes,
  for the standard and the locally small model.
-/

attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open AlgebraicGeometry RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u v w₁ w₂ w₃ w₄

namespace DCAG.DerivedModel

section RingedSpaces

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  (hX₁ : HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing X)))
  (hX₂ : HasDerivedCategory.{w₂} (SheafOfModules.{u} (structureSheafRing X)))
  (hY₁ : HasDerivedCategory.{w₃} (SheafOfModules.{u} (structureSheafRing Y)))
  (hY₂ : HasDerivedCategory.{w₄} (SheafOfModules.{u} (structureSheafRing Y)))

/-- The derived pullback of a morphism of ringed spaces commutes with the equivalences of two
models. -/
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

/-- The derived pullback of a morphism of schemes commutes with the equivalences of the standard
with the locally small model. It is an abbreviation, since it is a case of
`derivedPullbackModelEquivIso`. -/
abbrev schemeDerivedPullbackStandardModelEquivIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    @derivedPullback X.toRingedSpace Y.toRingedSpace f.toLRSHom.toShHom
          (HasDerivedCategory.standard _) (HasDerivedCategory.standard _) inferInstance ⋙
        (Scheme.Modules.derivedModelEquiv X).functor ≅
      (Scheme.Modules.derivedModelEquiv Y).functor ⋙ DCAG.Duality.derivedPullback f :=
  derivedPullbackModelEquivIso f.toLRSHom.toShHom _ _ _ _

end DCAG.DerivedModel
