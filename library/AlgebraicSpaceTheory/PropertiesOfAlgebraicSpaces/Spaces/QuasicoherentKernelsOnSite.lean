/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentKernelsOnSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts

/-!
# Kernels of quasi-coherent modules

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnSite_kernel`: the kernel of a morphism of
  quasi-coherent modules is quasi-coherent.
* `AlgebraicGeometry.Space.isClosedUnderKernels_quasicoherentSheaves`: the quasi-coherent modules
  are closed under kernels.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The kernel of a morphism of quasi-coherent modules is quasi-coherent. -/
theorem isQuasicoherentOnSite_kernel {M N : Modules.{u, m} B S hS F hF}
    (φ : M ⟶ N) [M.IsQuasicoherentOnSite] [N.IsQuasicoherentOnSite] :
    (kernel φ).IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_of_isCartesianOnAffineCharts _
    (isCartesianOnAffineCharts_kernel φ
      (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF M ‹_›)
      (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF N ‹_›))

/-- The quasi-coherent modules are closed under kernels. -/
theorem isClosedUnderKernels_quasicoherentSheaves :
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, m}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O))).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨φ, k, hk, hφ⟩
    have h₁ : SheafOfModules.IsQuasicoherentOnSite _ := hφ.1
    have h₂ : SheafOfModules.IsQuasicoherentOnSite _ := hφ.2
    exact ObjectProperty.prop_of_iso _
      (IsLimit.conePointUniqueUpToIso (kernelIsKernel φ) hk)
      (isQuasicoherentOnSite_kernel B S hS F hF φ)

end AlgebraicGeometry.Space

end
