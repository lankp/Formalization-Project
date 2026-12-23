/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Scheme.PerfectRing
import FourierMukai.WeakApproximability.Affine.SupportedTStructure
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Monad.Limits
import StacksFrontier.RingTheory.Dualizing.LocalCohomology.Basic
import StacksFrontier.RingTheory.Dualizing.LocalCohomology.RightAdjoint

/-!
# The inclusion of `D_{V(I)}(A)` in `D(A)` is coreflective

For a finitely generated ideal `I` of a commutative ring `A`, the inclusion of
`D_{V(I)}(A)` in `D(A)` is left adjoint to the local cohomology functor `RΓ_{V(I)}`
(AxiomMath's `Dualizing.localCohomologyAdjunction`, StacksFrontier, Stacks 0A6R).  Hence it is
coreflective and preserves the colimits that exist in `D_{V(I)}(A)`.

## Main results

* `RelativeWeakApprox.Affine.coreflective_ι_derivedPowerTorsionProperty`: the inclusion is
  coreflective.
* `RelativeWeakApprox.Affine.preservesColimitsOfShape_ι_derivedPowerTorsionProperty`: it
  preserves colimits.
* `RelativeWeakApprox.Affine.isLE_zero_ringObject`: `A[0]` lies in `D^{≤0}(A)`.
-/

@[expose] public section

namespace RelativeWeakApprox.Affine

open RelativeFM
open CategoryTheory CategoryTheory.Limits

universe u w v

noncomputable section

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

/-- `A[0]` lies in `D^{≤0}(A)`. -/
lemma isLE_zero_ringObject (A : Type u) [CommRing A] :
    (ringObject A).IsLE 0 := by
  unfold ringObject
  infer_instance

/-- The inclusion of `D_{V(I)}(A)` into `D(A)` is coreflective: its right adjoint is AxiomMath's
local cohomology functor `RΓ_{V(I)}` (Stacks 0A6Q). -/
noncomputable instance coreflective_ι_derivedPowerTorsionProperty (A : Type u) [CommRing A]
    (I : Ideal A) (hI : I.FG) :
    Coreflective (Dualizing.derivedPowerTorsionProperty.{u, u} A I hI).ι where
  R := Dualizing.localCohomologyFunctor A I hI
  adj := Dualizing.localCohomologyAdjunction A I hI

/-- The inclusion of `D_{V(I)}(A)` into `D(A)` preserves every colimit, since it is a left
adjoint. -/
theorem preservesColimitsOfShape_ι_derivedPowerTorsionProperty
    (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG) (J : Type w) [Category.{v} J] :
    PreservesColimitsOfShape J (Dualizing.derivedPowerTorsionProperty.{u, u} A I hI).ι :=
  (Dualizing.localCohomologyAdjunction A I hI).leftAdjoint_preservesColimits
    |>.preservesColimitsOfShape

end

end RelativeWeakApprox.Affine
