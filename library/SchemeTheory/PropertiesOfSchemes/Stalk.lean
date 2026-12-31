/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/Stalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# The stalk of a module on a scheme

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.moduleStalk` and
  `AlgebraicGeometry.Scheme.Modules.moduleStalkPresheaf`: the stalk at `x` of a module on a scheme
  `X` is a module over the local ring `𝒪_{X, x}`; the first is for `F.val.presheaf`, the second for
  `F.presheaf`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The stalk at `x` of a module on a scheme `X` is a module over the local ring `𝒪_{X, x}`, for the
presheaf `F.val.presheaf`. -/
noncomputable instance moduleStalk {X : Scheme.{u}} (F : X.Modules) (x : X) :
    Module (X.presheaf.stalk x) (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := X.presheaf) F.val x

/-- The stalk at `x` of a module on a scheme `X` is a module over the local ring `𝒪_{X, x}`, for the
presheaf `F.presheaf`. -/
noncomputable instance moduleStalkPresheaf {X : Scheme.{u}} (F : X.Modules) (x : X) :
    Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
  Scheme.Modules.moduleStalk F x

end AlgebraicGeometry.Scheme.Modules
