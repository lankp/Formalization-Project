/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QcohLimits/ClosedUnderKernels.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import SchemeTheory.Schemes.QcohLimits.Basic

/-!
# Quasi-coherent modules are closed under kernels

## Main results

* `AlgebraicGeometry.isClosedUnderKernels_isQuasicoherent`: the statement as an instance for the
  property of objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The quasi-coherent modules on a scheme are closed under kernels. -/
instance isClosedUnderKernels_isQuasicoherent (X : Scheme.{u}) :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, k, hk, ⟨hX, hY⟩⟩
    exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (IsLimit.conePointUniqueUpToIso (kernelIsKernel f) hk)
      (@DCAG.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel X _ _ f hX hY)

end AlgebraicGeometry
