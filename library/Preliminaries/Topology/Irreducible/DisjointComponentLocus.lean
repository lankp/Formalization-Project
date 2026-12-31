/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Irreducible/DisjointComponentLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sober
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# The locus where the irreducible components are disjoint

Let `Z` be the family of irreducible components of a space `X`. The points that lie on only one
member of `Z` form an open subset if there are finitely many; it is the disjoint union of open parts
of the components, and each part contains the generic point of its component.

## Main definitions

* `DCAG.Topology.Irreducible.disjointLocus`: the points that lie on at most one member of a family
  of sets.
* `DCAG.Topology.Irreducible.componentPart`: the part of a member in that locus.

## Main results

* `DCAG.Topology.Irreducible.isOpen_disjointLocus`: the locus is open for a finite family of closed
  sets.
* `DCAG.Topology.Irreducible.isOpen_componentPart`: the parts are open if the family covers the
  space.
* `DCAG.Topology.Irreducible.disjoint_componentPart`: the parts are disjoint.
* `DCAG.Topology.Irreducible.genericPoint_mem_componentPart`: a part contains the generic point of
  its component.

## References

* [Stacks Project, Tag 004V](https://stacks.math.columbia.edu/tag/004V)
* [Stacks Project, Tag 004W](https://stacks.math.columbia.edu/tag/004W)
-/

@[expose] public section

open Set

namespace DCAG.Topology.Irreducible

variable {X : Type*} {ι : Type*}

/-- The points that lie on at most one member of the family `Z`. -/
def disjointLocus (Z : ι → Set X) : Set X :=
  {x | ∀ i j, i ≠ j → x ∉ Z i ∩ Z j}

/-- A point lies in the disjointness locus if and only if it lies on no two distinct members of `Z`.
-/
theorem mem_disjointLocus {Z : ι → Set X} {x : X} :
    x ∈ disjointLocus Z ↔ ∀ i j, i ≠ j → x ∉ Z i ∩ Z j :=
  Iff.rfl

/-- The disjointness locus is the complement of the union of the intersections `Z i ∩ Z j` with
`i ≠ j`. -/
theorem disjointLocus_eq_compl (Z : ι → Set X) :
    disjointLocus Z = (⋃ i, ⋃ j, ⋃ _ : i ≠ j, Z i ∩ Z j)ᶜ := by
  ext x
  simp only [mem_disjointLocus, mem_compl_iff, mem_iUnion, not_exists]

/-- The points of `Z i` that lie on no other member of the family. -/
def componentPart (Z : ι → Set X) (i : ι) : Set X :=
  disjointLocus Z ∩ Z i

/-- A point lies in `componentPart Z i` if and only if it lies in the disjointness locus and in
`Z i`. -/
theorem mem_componentPart {Z : ι → Set X} {i : ι} {x : X} :
    x ∈ componentPart Z i ↔ x ∈ disjointLocus Z ∧ x ∈ Z i :=
  Iff.rfl

/-- The part `componentPart Z i` is contained in `Z i`. -/
theorem componentPart_subset (Z : ι → Set X) (i : ι) : componentPart Z i ⊆ Z i :=
  inter_subset_right

/-- The parts of two distinct members are disjoint. -/
theorem disjoint_componentPart {Z : ι → Set X} {i j : ι} (hij : i ≠ j) :
    Disjoint (componentPart Z i) (componentPart Z j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  exact hxi.1 i j hij ⟨hxi.2, hxj.2⟩

/-- If `Z` covers the space, the part of `Z i` consists of the points of the disjointness locus that
lie on no other member. -/
theorem componentPart_eq_diff {Z : ι → Set X} (hZcov : ⋃ i, Z i = univ) (i : ι) :
    componentPart Z i = disjointLocus Z \ ⋃ j ∈ ({i}ᶜ : Set ι), Z j := by
  ext x
  simp only [mem_componentPart, mem_sdiff, mem_iUnion, mem_compl_iff, mem_singleton_iff,
    not_exists, exists_prop, not_and]
  refine ⟨fun ⟨hx, hxi⟩ ↦ ⟨hx, fun j hj hxj ↦ hx i j (Ne.symm hj) ⟨hxi, hxj⟩⟩,
    fun ⟨hx, hxj⟩ ↦ ⟨hx, ?_⟩⟩
  obtain ⟨j, hj⟩ := iUnion_eq_univ_iff.1 hZcov x
  by_cases hji : j = i
  · exact hji ▸ hj
  · exact absurd hj (hxj j hji)

section Topology

variable [TopologicalSpace X]

/-- The disjointness locus of a finite family of closed sets is open. -/
theorem isOpen_disjointLocus [Finite ι] {Z : ι → Set X} (hZ : ∀ i, IsClosed (Z i)) :
    IsOpen (disjointLocus Z) := by
  rw [disjointLocus_eq_compl, isOpen_compl_iff]
  exact isClosed_iUnion_of_finite fun i ↦ isClosed_iUnion_of_finite fun j ↦
    isClosed_iUnion_of_finite fun _ ↦ (hZ i).inter (hZ j)

/-- The parts of a finite covering by closed sets are open. -/
theorem isOpen_componentPart [Finite ι] {Z : ι → Set X} (hZcl : ∀ i, IsClosed (Z i))
    (hZcov : ⋃ i, Z i = univ) (i : ι) : IsOpen (componentPart Z i) := by
  rw [componentPart_eq_diff hZcov, sdiff_eq]
  refine (isOpen_disjointLocus hZcl).inter ?_
  rw [isOpen_compl_iff]
  exact Set.Finite.isClosed_biUnion (Set.toFinite _) fun j _ ↦ hZcl j

/-- An irreducible component that contains the generic point of a component is that component. -/
@[ega "0 2.1.6"]
theorem eq_of_isGenericPoint_mem {Z W : Set X} (hZ : Z ∈ irreducibleComponents X)
    (hW : W ∈ irreducibleComponents X) {x : X} (hx : IsGenericPoint x Z) (hxW : x ∈ W) :
    Z = W := by
  have hZW : Z ⊆ W := by
    rw [← hx]
    exact (isClosed_of_mem_irreducibleComponents W hW).closure_subset_iff.2
      (singleton_subset_iff.2 hxW)
  exact hZW.antisymm (hZ.2 hW.1 hZW)

/-- The generic points of the members of an injective family of irreducible components lie in the
disjointness locus. -/
@[ega "I 7.1.6" "partial"]
theorem genericPoint_mem_disjointLocus {Z : ι → Set X}
    (hZ : ∀ i, Z i ∈ irreducibleComponents X) (hZinj : Function.Injective Z) {η : ι → X}
    (hη : ∀ i, IsGenericPoint (η i) (Z i)) (i : ι) : η i ∈ disjointLocus Z := by
  intro j k hjk hmem
  exact hjk (hZinj ((eq_of_isGenericPoint_mem (hZ i) (hZ j) (hη i) hmem.1).symm.trans
    (eq_of_isGenericPoint_mem (hZ i) (hZ k) (hη i) hmem.2)))

/-- A family that contains all irreducible components covers the space. -/
theorem iUnion_eq_univ_of_forall_exists_eq {Z : ι → Set X}
    (hZsurj : ∀ W ∈ irreducibleComponents X, ∃ i, Z i = W) : ⋃ i, Z i = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨i, hi⟩ := hZsurj _ (irreducibleComponent_mem_irreducibleComponents x)
  exact mem_iUnion.2 ⟨i, hi ▸ mem_irreducibleComponent⟩

/-- For an injective family of irreducible components, the generic point of `Z i` lies in the part
of `Z i`. -/
theorem genericPoint_mem_componentPart {Z : ι → Set X}
    (hZ : ∀ i, Z i ∈ irreducibleComponents X) (hZinj : Function.Injective Z) {η : ι → X}
    (hη : ∀ i, IsGenericPoint (η i) (Z i)) (i : ι) : η i ∈ componentPart Z i :=
  ⟨genericPoint_mem_disjointLocus hZ hZinj hη i, (hη i).mem⟩

end Topology

end DCAG.Topology.Irreducible
