/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentWeakSerreSchemeUniverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerre
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerreUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModuleEssSurjFromChart
import all AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerre

/-!
# Additions to `AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerre`

Declarations supplementing
`AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerre`, kept
in their own module.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- **The extension clause of Stacks 03M1 at the universe of the schemes.**  The middle term of a
short exact sequence of `𝒪_F`-modules whose outer terms are quasi-coherent is quasi-coherent. -/
instance isClosedUnderExtensions_quasicoherentSheaves_smallEtale :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O))).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {T} hT h₁ h₃ := by
    have : T.X₁.IsQuasicoherentOnSite := h₁
    have : T.X₃.IsQuasicoherentOnSite := h₃
    exact isQuasicoherent_middle_of_shortExact T hT
      (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF)
      (fun U hU => surjective_g_val_app_of_shortExact T hT
        (fun q hq hk W hW =>
          surjective_val_app_of_epi_of_kernel_isCartesian B S hS (X := ⟨F, hF⟩)
            q hq hk W hW)
        (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF T.X₁ h₁) U hU)

/- The weak Serre class of quasi-coherent `𝒪_F`-modules at the universe of the schemes is
`AlgebraicGeometry.Space.quasicoherentSheaves_isWeakSerreClass_schemeUniverse`
(`AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerreUnconditional`); it
is made an
instance here. -/
attribute [instance] quasicoherentSheaves_isWeakSerreClass_schemeUniverse

end AlgebraicGeometry.Space

end
