/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Mathlib.AlgebraicGeometry.Noetherian
import Preliminaries.Topology.Noetherian.LocallyConnected
public import SchemeTheory.PropertiesOfSchemes.Normal
import SchemeTheory.PropertiesOfSchemes.NormalConnectedIntegral

/-!
# The connected components of a normal locally Noetherian scheme

The connected components of a normal locally Noetherian scheme are open and integral.  They
correspond to the generic points of the scheme.

## Main results

* `AlgebraicGeometry.Scheme.isIntegral_of_eq_connectedComponent`: they are integral.
* `AlgebraicGeometry.Scheme.closure_eq_connectedComponent`: they are the closures of the generic
  points.
* `AlgebraicGeometry.Scheme.bijOn_connectedComponents_genericPoints`: there is exactly one for each
  generic point.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 033N.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Topology

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- The connected components of a locally Noetherian scheme are open. -/
theorem isOpen_connectedComponent (x : X) : IsOpen (_root_.connectedComponent x) :=
  have := IsLocallyNoetherianSpace.locallyConnectedSpace _
    (isLocallyNoetherianSpace_of_isLocallyNoetherian X)
  _root_.isOpen_connectedComponent

variable [IsNormal X]

/-- **The connected components of a normal locally Noetherian scheme are integral.**  This is
AxiomMath's `AlgebraicGeometry.isIntegral_of_isNormal_of_connectedSpace`. -/
theorem isIntegral_of_eq_connectedComponent {x : X} {U : X.Opens}
    (hU : (U : Set X) = _root_.connectedComponent x) : AlgebraicGeometry.IsIntegral U := by
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 (hU ▸ isConnected_connectedComponent)
  exact isIntegral_of_isNormal_of_connectedSpace _

/-- The connected component of a generic point `η` is the irreducible component of `η`. -/
theorem closure_eq_connectedComponent {η : X} (hη : η ∈ genericPoints X) :
    closure {η} = _root_.connectedComponent η := by
  let U : X.Opens := ⟨_, isOpen_connectedComponent η⟩
  have : AlgebraicGeometry.IsIntegral U := isIntegral_of_eq_connectedComponent (U := U) rfl
  have hi : IsIrreducible (_root_.connectedComponent η) :=
    isIrreducible_iff_irreducibleSpace.2 (inferInstance : IrreducibleSpace U)
  have hs := isIrreducible_singleton.closure.isConnected.isPreconnected.subset_connectedComponent
    (subset_closure (Set.mem_singleton η))
  exact subset_antisymm hs (hη.2 hi hs)

/-- **Every connected component of a normal locally Noetherian scheme contains exactly one generic
point.** -/
theorem bijOn_connectedComponents_genericPoints :
    Set.BijOn (ConnectedComponents.mk : X → _root_.ConnectedComponents X)
      (genericPoints X) Set.univ := by
  refine ⟨fun _ _ ↦ trivial, fun η hη ξ hξ h ↦ ?_, fun c _ ↦ ?_⟩
  · have hc := ConnectedComponents.coe_eq_coe.1 h
    rw [← closure_eq_connectedComponent hη, ← closure_eq_connectedComponent hξ] at hc
    exact IsGenericPoint.eq (S := closure {η}) rfl hc.symm
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨C, hC, hxC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {x}
      isIrreducible_singleton
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents C hC)
    refine ⟨ξ, by rwa [genericPoints, Set.mem_ofPred_eq, hξ.def], ?_⟩
    refine ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq ?_)
    exact hC.1.isConnected.isPreconnected.subset_connectedComponent (hξ.def ▸ subset_closure rfl)
      (hxC rfl)

end AlgebraicGeometry.Scheme
