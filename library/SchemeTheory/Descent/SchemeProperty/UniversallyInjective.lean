/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/SchemeProperty/UniversallyInjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Irreducible.GenericPoints
public import Preliminaries.Topology.Sober.Generization

/-!
# Generalizing maps and generic points

## Main results

* `AlgebraicGeometry.genericPoints_map_of_generalizingMap`: a generalizing map between quasi-sober
  `T₀` spaces maps generic points to generic points.

## References

* [Stacks Project, Tag 09NP](https://stacks.math.columbia.edu/tag/09NP)
-/

@[expose] public section

open TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A generalizing map between quasi-sober `T₀` spaces maps generic points to generic points. -/
lemma genericPoints_map_of_generalizingMap
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T0Space X] [T0Space Y]
    [QuasiSober X] [QuasiSober Y] (g : X → Y) (hg : GeneralizingMap g)
    {x : X} (hx : x ∈ genericPoints X) : g x ∈ genericPoints Y := by
  refine (mem_genericPoints_iff_forall_specializes_eq (g x)).2 fun y hy ↦ ?_
  obtain ⟨x', hx', rfl⟩ := hg hy
  rw [(mem_genericPoints_iff_forall_specializes_eq x).1 hx x' hx']

end AlgebraicGeometry
