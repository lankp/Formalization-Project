/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/IdealSheafDataSubmodule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Closure.ImageQuasicoherent
public import SchemeTheory.PropertiesOfSchemes.SubmoduleKernel

/-!
# Quasi-coherent ideal sheaves as submodules of the structure sheaf

## Main definitions

* `AlgebraicGeometry.Scheme.IdealSheafData.unitSubmodule`: a quasi-coherent ideal sheaf `I`, as a
  submodule of the structure sheaf: the kernel of the map to the structure sheaf of the closed
  subscheme given by `I`.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.unitSubmodule_obj_affine`: its sections over an affine
  open `U` are the ideal `I.ideal U`.
* `AlgebraicGeometry.Scheme.IdealSheafData.unitSubmodule_isQuasicoherent`: it is quasi-coherent.

## References

* [Stacks Project, Tag 01R8](https://stacks.math.columbia.edu/tag/01R8)
* [Stacks Project, Tag 01PQ](https://stacks.math.columbia.edu/tag/01PQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- A quasi-coherent ideal sheaf `I` as a submodule of the structure sheaf: the kernel of the map to
the structure sheaf of the closed subscheme given by `I`. -/
noncomputable def unitSubmodule (I : X.IdealSheafData) :
    (SheafOfModules.unit.{u} X.ringCatSheaf).Submodule :=
  DCAG.AlgebraicGeometry.RegularIdealSheaf.kernelSubmodule
    (SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom)

/-- The sections of `I.unitSubmodule` over an affine open `U` are the ideal `I.ideal U`. -/
lemma unitSubmodule_obj_affine (I : X.IdealSheafData) (U : X.affineOpens) :
    I.unitSubmodule.toSubmodule.obj (op U.1) = I.ideal U := by
  ext x
  have h : ((I.subschemeι.app U.1).hom (show Γ(X, U.1) from x) = 0) ↔
      (show Γ(X, U.1) from x) ∈ I.ideal U := by
    rw [← RingHom.mem_ker, I.ker_subschemeι_app]
  exact h

/-- The submodule of the structure sheaf given by a quasi-coherent ideal sheaf is quasi-coherent. -/
instance unitSubmodule_isQuasicoherent (I : X.IdealSheafData) :
    I.unitSubmodule.toSheafOfModules.IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (SheafOfModules.Submodule.kernelIso
      (SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom)).symm
    (isQuasicoherent_kernel_unitToPushforwardObjUnit I.subschemeι)

end AlgebraicGeometry.Scheme.IdealSheafData
