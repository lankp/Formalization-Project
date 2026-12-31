/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GenericPointGluing/GenericPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Stalk

/-!
# The local scheme at a generic point

## Main results

* `DCAG.AlgebraicGeometry.GenericPointGluing.range_fromSpecStalk_genericPoint`: the image of `Spec
  𝒪_{X, η} ⟶ X` is `{η}` for the generic point `η` of an irreducible component.
* `DCAG.AlgebraicGeometry.GenericPointGluing.fromSpecStalk_preimage_eq_top`,
  `fromSpecStalk_preimage_eq_bot`: the preimage of an open is everything if it contains `η`, and
  empty otherwise.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.GenericPointGluing

variable {X : Scheme.{u}}

/-- The only generalization of a generic point is itself: the closure of a generalization is an
irreducible closed set containing an irreducible component, hence equal to it, and schemes are
`T0`. -/
theorem eq_of_specializes_genericPoint {η y : X} (hη : η ∈ genericPoints X) (h : y ⤳ η) :
    y = η :=
  (h.antisymm (specializes_iff_mem_closure.2
    (hη.2 isIrreducible_singleton.closure h.closure_subset (subset_closure rfl)))).eq

/-- The range of `Spec 𝒪_{X, η} ⟶ X` at a generic point is the single point `η`. -/
theorem range_fromSpecStalk_genericPoint {η : X} (hη : η ∈ genericPoints X) :
    Set.range (X.fromSpecStalk η).base = {η} := by
  rw [Scheme.range_fromSpecStalk]
  exact Set.eq_singleton_iff_unique_mem.2
    ⟨specializes_rfl, fun y hy ↦ eq_of_specializes_genericPoint hη hy⟩

/-- Every point of `Spec 𝒪_{X, η}` maps to the generic point `η`. -/
theorem base_fromSpecStalk_genericPoint {η : X} (hη : η ∈ genericPoints X)
    (z : Spec (X.presheaf.stalk η)) : (X.fromSpecStalk η).base z = η := by
  have hz := Set.mem_range_self (f := (X.fromSpecStalk η).base) z
  rwa [range_fromSpecStalk_genericPoint hη, Set.mem_singleton_iff] at hz

/-- An open set containing a generic point pulls back to everything along `Spec 𝒪_{X, η} ⟶ X`. -/
theorem fromSpecStalk_preimage_eq_top {η : X} (hη : η ∈ genericPoints X) {U : X.Opens}
    (hU : η ∈ U) : (X.fromSpecStalk η) ⁻¹ᵁ U = ⊤ := by
  refine Opens.ext (Set.eq_univ_iff_forall.2 fun z ↦ ?_)
  change (X.fromSpecStalk η).base z ∈ U
  rwa [base_fromSpecStalk_genericPoint hη z]

/-- An open set missing a generic point pulls back to nothing along `Spec 𝒪_{X, η} ⟶ X`. -/
theorem fromSpecStalk_preimage_eq_bot {η : X} (hη : η ∈ genericPoints X) {U : X.Opens}
    (hU : η ∉ U) : (X.fromSpecStalk η) ⁻¹ᵁ U = ⊥ := by
  refine Opens.ext (Set.eq_empty_iff_forall_notMem.2 fun z hz ↦ ?_)
  exact hU (Set.mem_of_eq_of_mem (base_fromSpecStalk_genericPoint hη z).symm hz)

end DCAG.AlgebraicGeometry.GenericPointGluing
