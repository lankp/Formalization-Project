/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/DiagonalKernelTower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardTExactness
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.DiagonalKernel

/-!
# The diagonal kernel of a separated morphism

For a separated morphism `X ⟶ S` with diagonal `Δ` the diagonal kernel `RΔ_*𝒪_X` is the module
`Δ_*𝒪_X` in degree zero.

## Main definitions

* `AlgebraicGeometry.diagonalKernelIsoSingle`: this isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

namespace AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {S X : Scheme.{u}} (f : X ⟶ S)

/-- For a separated morphism the diagonal kernel `RΔ_*𝒪_X` is `Δ_*𝒪_X` in degree zero ([Stacks, Tag
01XC]). -/
def diagonalKernelIsoSingle [IsSeparated f] :
    diagonalKernel f ≅ (DerivedCategory.singleFunctor (pullback f f).Modules 0).obj
      ((Scheme.Modules.pushforward (pullback.diagonal f)).obj
        (SheafOfModules.unit X.ringCatSheaf)) :=
  (DCAG.AlgebraicGeometry.AffinePushforwardTExactness.derivedPushforwardSingleIso
    (pullback.diagonal f) 0 (SheafOfModules.unit X.ringCatSheaf)
    (show (SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent from inferInstance)).symm

end AlgebraicGeometry
