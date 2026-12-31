/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Curve/ProjectiveCompletion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Topology.Dimension.DimensionLEOne
public import Preliminaries.Topology.Noetherian.GenericPointsDenseOpen
public import SchemeTheory.MorphismsOfSchemes.Dominant.GenericPoints
public import SchemeTheory.Varieties.Defs.Dimension.Trdeg
public import SchemeTheory.Varieties.HQuasiProjectiveDimensionOne.Basic
import SchemeTheory.MoreOnMorphisms.Basic
import SchemeTheory.MoreOnMorphisms.NowhereDenseFibres.FibrePoints
import SchemeTheory.MoreOnMorphisms.NowhereDenseFibres.Topology

/-!
# The complement of a dense open subset in dimension at most one

Let `Z` be a Noetherian sober space of dimension at most one. The complement of an open subset that
contains the generic points of all irreducible components is a finite set of closed points. For a
scheme `X̄` of dimension at most one with a dense open subscheme `X`, this describes the boundary
`X̄ \ X` in [Stacks, Tag 0BXV].

## Main results

The elided prefix is `DCAG.CurveProjectiveCompletion`.

* `exists_specializes_mem_of_genericPoints_subset`: every point is a specialization of a point of a
  subset that contains all generic points.
* `finite_compl_of_genericPoints_subset`: the complement is a finite set of closed points.

## References

* [Stacks Project, Tag 0BXV](https://stacks.math.columbia.edu/tag/0BXV)
-/

@[expose] public section

open TopologicalSpace

universe u

namespace DCAG.CurveProjectiveCompletion

/-! ### Generic points and dense opens -/

/-- Let `U` be a subset of a sober space that contains the generic points of all irreducible
components. Then every point is a specialization of some point of `U`. -/
theorem exists_specializes_mem_of_genericPoints_subset {Z : Type*} [TopologicalSpace Z]
    [T0Space Z] [QuasiSober Z] {U : Set Z} (hgeneric : genericPoints Z ⊆ U) (z : Z) :
    ∃ η : Z, η ⤳ z ∧ η ∈ U := by
  have hirr : IsIrreducible (irreducibleComponent z) := isIrreducible_irreducibleComponent
  refine ⟨hirr.genericPoint, ?_, hgeneric ?_⟩
  · exact (hirr.isGenericPoint_genericPoint isClosed_irreducibleComponent).specializes
      mem_irreducibleComponent
  · change closure ({hirr.genericPoint} : Set Z) ∈ irreducibleComponents Z
    rw [(hirr.isGenericPoint_genericPoint isClosed_irreducibleComponent).def]
    exact irreducibleComponent_mem_irreducibleComponents z

/-- Let `Z` be a Noetherian sober space of dimension at most one, and let `U` be an open subset that
contains the generic points of all irreducible components. Then the complement of `U` is a finite
set of closed points. See also [EGA, II 7.4.3]. -/
theorem finite_compl_of_genericPoints_subset {Z : Type*} [TopologicalSpace Z] [T0Space Z]
    [QuasiSober Z] [NoetherianSpace Z] {U : Set Z} (hU : IsOpen U)
    (hdim : topologicalKrullDim Z ≤ 1) (hgeneric : genericPoints Z ⊆ U) :
    (Uᶜ).Finite ∧ ∀ z ∈ Uᶜ, IsClosed ({z} : Set Z) := by
  have hC (C) (hC : C ∈ irreducibleComponents Z) : ¬ C ⊆ Uᶜ := fun h ↦
    have hη := genericPoints.isGenericPoint_ofComponent ⟨C, hC⟩
    h hη.mem (hgeneric (genericPoints.ofComponent ⟨C, hC⟩).2)
  exact ⟨DCAG.Topology.Dimension.finite_of_not_irreducibleComponent_subset hdim
      hU.isClosed_compl hC,
    fun _ hz ↦ DCAG.Topology.Dimension.isClosed_singleton_of_not_irreducibleComponent_subset hdim
      hU.isClosed_compl hC hz⟩

end DCAG.CurveProjectiveCompletion
