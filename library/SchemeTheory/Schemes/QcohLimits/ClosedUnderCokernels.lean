/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QcohLimits/ClosedUnderCokernels.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits

/-!
# Quasi-coherent modules are closed under cokernels

## Main results

* `AlgebraicGeometry.isClosedUnderCokernels_isQuasicoherent`: the statement as an instance for the
  property of objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The quasi-coherent modules on a scheme are closed under cokernels. -/
instance isClosedUnderCokernels_isQuasicoherent (X : Scheme.{u}) :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, c, hc, ⟨hX, hY⟩⟩
    exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel f) hc)
      (@DCAG.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_cokernel X _ _ f hX hY)

end AlgebraicGeometry
