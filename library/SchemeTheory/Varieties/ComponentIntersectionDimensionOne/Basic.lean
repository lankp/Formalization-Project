/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ComponentIntersectionDimensionOne/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Preliminaries.Topology.Dimension.DimensionLEOne
public import Preliminaries.Topology.Irreducible.DisjointComponentLocus

/-!
# Where the irreducible components of a one-dimensional space meet

On a Noetherian sober space of Krull dimension at most one, two distinct irreducible components
meet in a *finite* set of *closed* points. Equivalently, the complement of
`DCAG.Topology.Irreducible.disjointLocus` — the locus of points lying on at most one
component — is finite and consists of closed points.

## Main results

* `DCAG.ComponentIntersection.finite_compl_disjointLocus`: the complement of the disjointness locus
  of an
  injective enumeration of all the irreducible components is finite.

## Implementation notes

The closed-point statement does not need the space to be Noetherian; the finiteness statement does.
Only `≤ 1` is assumed, so the results include the zero-dimensional case.

`discreteTopology_of_finite_of_isClosed` does not assume the ambient space `T1`, unlike
`Set.Finite.isDiscrete`.

## References

* [Stacks Project, Tag 09NX](https://stacks.math.columbia.edu/tag/09NX)
* [Stacks Project, Tag 09NE](https://stacks.math.columbia.edu/tag/09NE)
-/

public section

open Set TopologicalSpace DCAG.Topology.Irreducible AlgebraicGeometry

universe u

namespace DCAG.ComponentIntersection

section General

variable {X : Type*} [TopologicalSpace X]

variable [T0Space X] [QuasiSober X] {ι : Type*} [Finite ι] {Z : ι → Set X}

/-- The complement of the disjointness locus of an enumeration of the irreducible components is
closed and contains no irreducible component. -/
private theorem isClosed_and_forall_not_subset_compl_disjointLocus
    {Y : Type*} [TopologicalSpace Y] [QuasiSober Y] {κ : Type*} [Finite κ] {Z : κ → Set Y}
    (hZ : ∀ i, Z i ∈ irreducibleComponents Y) (hZinj : Function.Injective Z)
    (hZsurj : ∀ W ∈ irreducibleComponents Y, ∃ i, Z i = W) :
    IsClosed (disjointLocus Z)ᶜ ∧ ∀ C ∈ irreducibleComponents Y, ¬ C ⊆ (disjointLocus Z)ᶜ := by
  have hZcl : ∀ i, IsClosed (Z i) := fun i ↦ isClosed_of_mem_irreducibleComponents _ (hZ i)
  choose η hη using fun i : κ ↦ QuasiSober.sober (hZ i).1 (hZcl i)
  refine ⟨(isOpen_disjointLocus hZcl).isClosed_compl, ?_⟩
  rintro _ hW hsub
  obtain ⟨i, rfl⟩ := hZsurj _ hW
  exact hsub (hη i ▸ subset_closure (mem_singleton (η i)))
    (genericPoint_mem_disjointLocus hZ hZinj hη i)

variable [NoetherianSpace X]

/-- **The locus where the irreducible components of a Noetherian sober space of Krull dimension at
most one fail to be disjoint is finite.** -/
public theorem finite_compl_disjointLocus (hdim : topologicalKrullDim X ≤ 1)
    (hZ : ∀ i, Z i ∈ irreducibleComponents X) (hZinj : Function.Injective Z)
    (hZsurj : ∀ W ∈ irreducibleComponents X, ∃ i, Z i = W) :
    ((disjointLocus Z)ᶜ).Finite := by
  obtain ⟨hcl, hC⟩ := isClosed_and_forall_not_subset_compl_disjointLocus hZ hZinj hZsurj
  exact DCAG.Topology.Dimension.finite_of_not_irreducibleComponent_subset hdim hcl hC

end General

section Scheme

variable (X : Scheme.{u}) [IsNoetherian X]

/-- **On a Noetherian scheme of dimension at most one the locus where the irreducible components
fail to be disjoint is finite.** -/
public theorem finite_compl_disjointLocus_irreducibleComponents
    (hdim : topologicalKrullDim (X : Type u) ≤ 1) :
    ((disjointLocus (Subtype.val : irreducibleComponents (X : Type u) → Set X))ᶜ).Finite := by
  have : Finite (irreducibleComponents (X : Type u)) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  have _ : NoetherianSpace (X : Type u) := IsNoetherian.noetherianSpace
  exact finite_compl_disjointLocus hdim (fun C ↦ C.2) Subtype.val_injective
    fun W hW ↦ ⟨⟨W, hW⟩, rfl⟩

end Scheme

end DCAG.ComponentIntersection

end
