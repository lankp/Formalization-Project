/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/PerfectPushforwardTorDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChangeTorAmplitude
public import Preliminaries.MoreOnAlgebra.Tor.IndependenceBaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Triangle
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace

/-!
# Finite Tor dimension in distinguished triangles

Over a commutative ring, complexes of finite Tor dimension are closed under isomorphisms. If the
third object of a distinguished triangle and one of the first two have finite Tor dimension, then so
has the other.

## Main results

* `DCAG.TorAmplitude.hasFiniteTorDimensionCanonical_of_iso`: invariance under isomorphisms.
* `DCAG.TorAmplitude.hasFiniteTorDimensionCanonical_obj₁`,
  `DCAG.TorAmplitude.hasFiniteTorDimensionCanonical_obj₂`: the first and the second object of a
  distinguished triangle.

## References

* [Stacks Project, Tag 0655](https://stacks.math.columbia.edu/tag/0655)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Pretriangulated

universe u

namespace DCAG.TorAmplitude

variable {R : Type u} [CommRing R]

attribute [local instance 10000] HasDerivedCategory.standard

/-- A complex that is isomorphic to one of finite Tor dimension has finite Tor dimension. -/
theorem hasFiniteTorDimensionCanonical_of_iso {K L : DerivedCategory (ModuleCat.{u} R)}
    (e : K ≅ L) (h : HasFiniteTorDimensionCanonical R K) : HasFiniteTorDimensionCanonical R L := by
  obtain ⟨a, b, hab⟩ := (hasFiniteTorDimensionCanonical_iff_exists_hasTorAmplitudeCanonical R K).1 h
  exact (hasFiniteTorDimensionCanonical_iff_exists_hasTorAmplitudeCanonical R L).2
    ⟨a, b, AlgebraicGeometry.BaseChangeTorAmplitude.hasTorAmplitudeCanonical_of_iso e a b hab⟩

/-- A complex with Tor amplitude in an interval has Tor amplitude in every larger interval. -/
theorem hasTorAmplitudeCanonical_mono {K : DerivedCategory (ModuleCat.{u} R)} {a b a' b' : ℤ}
    (h : HasTorAmplitudeCanonical R K a b) (ha : a' ≤ a) (hb : b ≤ b') :
    HasTorAmplitudeCanonical R K a' b' :=
  (hasTorAmplitudeIn_canonical_iff R K a' b').1 fun M i hi =>
    (hasTorAmplitudeIn_canonical_iff R K a b).2 h M i (by lia)

/-- Two complexes of finite Tor dimension have Tor amplitude in a common interval. -/
private theorem exists_hasTorAmplitudeCanonical_pair {K L : DerivedCategory (ModuleCat.{u} R)}
    (hK : HasFiniteTorDimensionCanonical R K) (hL : HasFiniteTorDimensionCanonical R L) :
    ∃ a b : ℤ, HasTorAmplitudeCanonical R K a b ∧ HasTorAmplitudeCanonical R L a b := by
  obtain ⟨a₁, b₁, h₁⟩ :=
    (hasFiniteTorDimensionCanonical_iff_exists_hasTorAmplitudeCanonical R _).1 hK
  obtain ⟨a₂, b₂, h₂⟩ :=
    (hasFiniteTorDimensionCanonical_iff_exists_hasTorAmplitudeCanonical R _).1 hL
  exact ⟨min a₁ a₂, max b₁ b₂, hasTorAmplitudeCanonical_mono h₁ (by lia) (by lia),
    hasTorAmplitudeCanonical_mono h₂ (by lia) (by lia)⟩

/-- If the second and the third object of a distinguished triangle have finite Tor dimension, then
so has the first. -/
theorem hasFiniteTorDimensionCanonical_obj₁ (T : Triangle (DerivedCategory (ModuleCat.{u} R)))
    (hT : T ∈ distTriang _) (h₂ : HasFiniteTorDimensionCanonical R T.obj₂)
    (h₃ : HasFiniteTorDimensionCanonical R T.obj₃) : HasFiniteTorDimensionCanonical R T.obj₁ := by
  obtain ⟨a, b, h₂, h₃⟩ := exists_hasTorAmplitudeCanonical_pair h₂ h₃
  exact (hasFiniteTorDimensionCanonical_iff_exists_hasTorAmplitudeCanonical R _).2
    ⟨a - 1 + 1, b + 1, (hasTorAmplitudeIn_canonical_iff R _ _ _).1
    (DCAG.TorAmplitudeTriangle.hasTorAmplitudeIn_obj₁_of_obj₂_obj₃ _ T hT (a - 1) b
      ((hasTorAmplitudeIn_canonical_iff R _ _ _).2
        (hasTorAmplitudeCanonical_mono h₂ (by lia) (by lia)))
      ((hasTorAmplitudeIn_canonical_iff R _ _ _).2
        (hasTorAmplitudeCanonical_mono h₃ (by lia) (by lia))))⟩

/-- If the first and the third object of a distinguished triangle have finite Tor dimension, then so
has the second. -/
theorem hasFiniteTorDimensionCanonical_obj₂ (T : Triangle (DerivedCategory (ModuleCat.{u} R)))
    (hT : T ∈ distTriang _) (h₁ : HasFiniteTorDimensionCanonical R T.obj₁)
    (h₃ : HasFiniteTorDimensionCanonical R T.obj₃) : HasFiniteTorDimensionCanonical R T.obj₂ := by
  obtain ⟨a, b, h₁, h₃⟩ := exists_hasTorAmplitudeCanonical_pair h₁ h₃
  exact (hasFiniteTorDimensionCanonical_iff_exists_hasTorAmplitudeCanonical R _).2
    ⟨_, _, (hasTorAmplitudeIn_canonical_iff R _ _ _).1
    (DCAG.TorAmplitudeTriangle.hasTorAmplitudeIn_obj₂_of_obj₁_obj₃ _ T hT _ _
      ((hasTorAmplitudeIn_canonical_iff R _ _ _).2 h₁)
      ((hasTorAmplitudeIn_canonical_iff R _ _ _).2 h₃))⟩

end DCAG.TorAmplitude

end
