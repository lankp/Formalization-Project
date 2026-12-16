import FourierMukai.Scheme.AffineSupportedTStructure
import FourierMukai.Scheme.PerfectRing
import FourierMukai.WeakApproximability.AisleClosure
import FourierMukai.WeakApproximability.GluedAisle
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.Tactic
import StacksFrontier.RingTheory.Dualizing.LocalCohomology.Basic
import StacksFrontier.RingTheory.Dualizing.LocalCohomology.RightAdjoint

@[expose] public section

namespace RelativeFM.SupportedAisleM6

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open ZeroObject

universe w₁ w₂ v₁ v₂ u₁ u₂ u w v

noncomputable section

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

/-- The regular module in degree zero has the expected standard bound. -/
lemma ringObject_isLE_zero (A : Type u) [CommRing A] :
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
end RelativeFM.SupportedAisleM6
