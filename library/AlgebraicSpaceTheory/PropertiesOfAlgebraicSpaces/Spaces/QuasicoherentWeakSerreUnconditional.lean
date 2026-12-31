/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentWeakSerreUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CokernelAffineSurjectivity
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentKernelsUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModuleEssSurjFromChart

/-!
# The quasi-coherent modules on an algebraic space form a weak Serre subcategory

Quasi-coherence of `𝒪_F`-modules in the universe of the schemes is closed under kernels, cokernels
and extensions (Stacks 03M1, parts (3) and (4)), so the quasi-coherent modules form a weak Serre
subcategory (Stacks 0754).

## Main results

* `AlgebraicGeometry.Space.isClosedUnderExtensions_quasicoherentSheaves_schemeUniverse`: extensions.
* `AlgebraicGeometry.Space.quasicoherentSheaves_isWeakSerreClass_schemeUniverse`: the weak Serre
  subcategory.

## References

* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 0754](https://stacks.math.columbia.edu/tag/0754)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.SheafOfModules.Tensor (ringSheaf)

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- An extension of quasi-coherent `𝒪_F`-modules is quasi-coherent (Stacks 03M1, part (4)). -/
theorem isClosedUnderExtensions_quasicoherentSheaves_schemeUniverse :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (ringSheaf (smallEtaleRingedSite B S hS F hF).O)).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {T} hT h₁ h₃ := by
    have : T.X₁.IsQuasicoherentOnSite := h₁
    have : T.X₃.IsQuasicoherentOnSite := h₃
    have hX₁ := isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF T.X₁ h₁
    obtain ⟨e, -⟩ := SheafOfModules.exists_isKernelIso_of_shortExact hT
    exact isQuasicoherent_middle_of_shortExact T hT
      (surjective_val_app_of_epi_of_kernel_isCartesian B S hS (X := ⟨F, hF⟩) T.g hT.epi_g
        (IsCartesianOnAffineCharts.of_iso e hX₁))

/-- The quasi-coherent `𝒪_F`-modules form a weak Serre subcategory (Stacks 03M1 and 0754). -/
theorem quasicoherentSheaves_isWeakSerreClass_schemeUniverse :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (ringSheaf (smallEtaleRingedSite B S hS F hF).O)).IsWeakSerreClass :=
  let := isClosedUnderKernels_quasicoherentSheaves_schemeUniverse B S hS F hF
  let := isClosedUnderCokernels_quasicoherentSheaves B S hS F hF
  let := isClosedUnderExtensions_quasicoherentSheaves_schemeUniverse B S hS F hF
  quasicoherentSheaves_isWeakSerreClass B S hS F hF

end AlgebraicGeometry.Space
