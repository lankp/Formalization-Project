/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ComponentMultiplicity/Reduced.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.ComponentDegrees.Basic

/-!
# The one-dimensional component of an irreducible scheme of dimension one

An irreducible scheme of dimension one has exactly one one-dimensional irreducible component, whose
generic point is that of the scheme.

## Main results

* `DCAG.AlgebraicGeometry.ComponentDegrees.genericPointsOne_eq_singleton`: the set of generic points
  of one-dimensional components consists of the generic point of the scheme.
* `DCAG.AlgebraicGeometry.ComponentDegrees.genericPoint_mem_genericPointsOne`: the generic
  point is in this set.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace DCAG.AlgebraicGeometry.ComponentDegrees

universe u

/-- The generic point of an irreducible scheme of dimension one is the only generic point of a
one-dimensional irreducible component. -/
theorem genericPointsOne_eq_singleton (X : Scheme.{u}) [IrreducibleSpace X]
    (hX : topologicalKrullDim (X : Type u) = 1) :
    genericPointsOne X = {genericPoint (X : Type u)} := by
  have hgp : genericPoints (X : Type u) = {genericPoint (X : Type u)} := genericPoints_eq_singleton
  have hcl : closure ({genericPoint (X : Type u)} : Set X) = Set.univ := by
    simp [genericPoint_closure (α := (X : Type u))]
  have hdimcl : topologicalKrullDim (closure ({genericPoint (X : Type u)} : Set X)) = 1 := by
    rw [hcl]
    exact (IsHomeomorph.topologicalKrullDim_eq _
      (Homeomorph.Set.univ (X : Type u)).isHomeomorph).trans hX
  ext x
  rw [mem_genericPointsOne_iff, hgp, Set.mem_singleton_iff]
  refine ⟨fun h ↦ h.1, ?_⟩
  rintro rfl
  exact ⟨rfl, hdimcl⟩

/-- The generic point of an irreducible scheme of dimension one is the generic point of a
one-dimensional irreducible component. -/
theorem genericPoint_mem_genericPointsOne (X : Scheme.{u}) [IrreducibleSpace X]
    (hX : topologicalKrullDim (X : Type u) = 1) :
    genericPoint (X : Type u) ∈ genericPointsOne X :=
  genericPointsOne_eq_singleton X hX ▸ Set.mem_singleton _

end DCAG.AlgebraicGeometry.ComponentDegrees
