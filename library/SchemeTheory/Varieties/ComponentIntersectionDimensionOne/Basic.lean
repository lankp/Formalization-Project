/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ComponentIntersectionDimensionOne/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Preliminaries.Topology.Dimension.DimensionLEOne

/-!
# Where the irreducible components of a one-dimensional space meet

In a Noetherian sober space of Krull dimension at most one, only finitely many points are on more
than one irreducible component. The set of these points is the complement of
`DCAG.Topology.Irreducible.disjointLocus`.

## Main results

* `DCAG.ComponentIntersection.finite_compl_disjointLocus`: the finiteness for a finite family that
  enumerates the irreducible components of a space.
* `DCAG.ComponentIntersection.finite_compl_disjointLocus_irreducibleComponents`: the finiteness for
  the irreducible components of a Noetherian scheme.

## References

* [Stacks Project, Tag 09NX](https://stacks.math.columbia.edu/tag/09NX)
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

/-- Let `Z` be an enumeration, without repetition, of the irreducible components of a Noetherian
sober space of Krull dimension at most one. Then only finitely many points are on more than one of
the sets `Z i`. -/
theorem finite_compl_disjointLocus (hdim : topologicalKrullDim X ≤ 1)
    (hZ : ∀ i, Z i ∈ irreducibleComponents X) (hZinj : Function.Injective Z)
    (hZsurj : ∀ W ∈ irreducibleComponents X, ∃ i, Z i = W) :
    ((disjointLocus Z)ᶜ).Finite := by
  obtain ⟨hcl, hC⟩ := isClosed_and_forall_not_subset_compl_disjointLocus hZ hZinj hZsurj
  exact DCAG.Topology.Dimension.finite_of_not_irreducibleComponent_subset hdim hcl hC

end General

section Scheme

variable (X : Scheme.{u}) [IsNoetherian X]

/-- In a Noetherian scheme of dimension at most one, only finitely many points are on more than one
irreducible component. -/
theorem finite_compl_disjointLocus_irreducibleComponents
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
