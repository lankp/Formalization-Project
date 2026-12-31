/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/IdealPowerDegreeFiltration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.AlgebraicAndFormalGeometry.AdicInverseSystem.Sections
public import SchemeTheory.CohomologyOfSchemes.Coherent.ArtinRees
public import SchemeTheory.Schemes.Duality.SheafSubquotient
import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
import SchemeTheory.AlgebraicAndFormalGeometry.Completion.Quasicoherent.IdealPowerMultiple

/-!
# The kernel of a morphism of quasi-coherent modules

The submodule of the sections that a morphism of quasi-coherent modules takes to zero is
quasi-coherent.

## Main results

* `isQuasicoherent_kernelSubmodule`: this statement.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

namespace DCAG.Duality

variable {X : Scheme.{u}}

attribute [local instance] DCAG.Algebraization.sectionsModuleΓSheaf

/-! ### Kernels -/

/-- The submodule of the sections in the kernel of a morphism of quasi-coherent modules is
quasi-coherent. -/
lemma isQuasicoherent_kernelSubmodule {M N : X.Modules} (g : M ⟶ N) (hM : M.IsQuasicoherent)
    (hN : N.IsQuasicoherent) :
    ((DCAG.Algebraization.kernelSubmodule g).toSheafOfModules : X.Modules).IsQuasicoherent :=
  have := hM
  have := hN
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (DCAG.Algebraization.kernelSubmoduleIso g).symm
    (DCAG.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel g)

end DCAG.Duality
