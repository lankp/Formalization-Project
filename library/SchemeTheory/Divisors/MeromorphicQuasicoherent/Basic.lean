/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MeromorphicQuasicoherent/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.FieldTheory.CardinalEmb
public import Mathlib.RingTheory.Etale.QuasiFinite
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import SchemeTheory.Divisors.GenericPointDecomposition.Defs
public import SchemeTheory.Divisors.GenericPointGluing.GenericPoints
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic

/-!
# Quasi-coherence at a generic point

## Main results

* `DCAG.AlgebraicGeometry.MeromorphicQuasicoherent.isAffineHom_fromSpecStalk`: `Spec 𝒪_{X, η} ⟶ X`
  is affine for the generic point `η` of an irreducible component.
* `DCAG.AlgebraicGeometry.MeromorphicQuasicoherent.isQuasicoherent_genericPointStalkModule`: the
  pushforward of its structure sheaf is quasi-coherent.

## References

* [Stacks Project, Tag 02OW](https://stacks.math.columbia.edu/tag/02OW)
* [Stacks Project, Tag 0EMH](https://stacks.math.columbia.edu/tag/0EMH)
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace Opposite
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.MeromorphicQuasicoherent

open DCAG.AlgebraicGeometry.GenericPointDecomposition
open DCAG.AlgebraicGeometry.GenericPointGluing

/-- At a generic point `η` of a scheme `X`, the canonical morphism `Spec 𝒪_{X, η} ⟶ X` is affine:
the preimage of an open set is the whole of `Spec 𝒪_{X, η}` when it contains `η` and empty
otherwise, and both are affine. -/
theorem isAffineHom_fromSpecStalk {X : Scheme.{u}} {η : X} (hη : η ∈ genericPoints X) :
    IsAffineHom (X.fromSpecStalk η) := by
  refine ⟨fun U _ ↦ ?_⟩
  by_cases h : η ∈ U
  · rw [fromSpecStalk_preimage_eq_top hη h]
    exact isAffineOpen_top _
  · rw [fromSpecStalk_preimage_eq_bot hη h]
    exact isAffineOpen_bot _

/-- The contribution of a generic point to the sheaf of meromorphic functions is quasi-coherent:
it is the direct image of a quasi-coherent module along an affine morphism. -/
instance isQuasicoherent_genericPointStalkModule (X : Scheme.{u}) (η : genericPoints X) :
    (genericPointStalkModule X η).IsQuasicoherent :=
  letI : IsAffineHom (X.fromSpecStalk η.1) := isAffineHom_fromSpecStalk η.2
  AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom (X.fromSpecStalk η.1)
    (SheafOfModules.unit (Spec (X.presheaf.stalk η.1)).ringCatSheaf)

end DCAG.AlgebraicGeometry.MeromorphicQuasicoherent
