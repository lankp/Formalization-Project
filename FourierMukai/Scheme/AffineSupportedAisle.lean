import FourierMukai.Scheme.AffineSupportedTStructure
import FourierMukai.Scheme.PerfectRing
import FourierMukai.WeakApproximability.AisleClosure
import FourierMukai.WeakApproximability.GluedAisle
import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.Tactic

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

/-- The supported inclusion is coreflective: its right adjoint is the explicit
local-cohomology functor. -/
noncomputable instance affineDZι_coreflective (A : Type u) [CommRing A] (f : A) :
    Coreflective (affineDZι A f) where
  R := AffineLocalCohomology.jStar A f
  adj := AffineLocalCohomology.jShriekAdj A f

/-- The supported inclusion preserves every colimit, since it is a left
adjoint. -/
theorem affineDZι_preservesColimitsOfShape
    (A : Type u) [CommRing A] (f : A) (J : Type w) [Category.{v} J] :
    PreservesColimitsOfShape J (affineDZι A f) :=
  (AffineLocalCohomology.jShriekAdj A f).leftAdjoint_preservesColimits.preservesColimitsOfShape

end
end RelativeFM.SupportedAisleM6
