/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleReducedDimensionOne/Components.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.Varieties.ComponentIntersectionDimensionOne.Basic

/-!
# The irreducible components as closed subschemes

The irreducible components of a scheme, with their reduced structures, are a closed cover. In a
Noetherian scheme of dimension at most one only finitely many points are on two components.

## Main definitions

The elided prefix is `DCAG.AmpleReducedDimensionOne`.

* `componentCloseds`: an irreducible component as a closed subset.
* `componentScheme`: an irreducible component as a reduced closed subscheme, with its closed
  immersion `componentι`.
* `componentOverlap`: the set of points on more than one irreducible component.

## Main results

* `exists_componentι_eq`: every point is on an irreducible component.
* `existsUnique_mem_of_notMem_componentOverlap`: a point outside the overlap is on exactly one
  component.
* `finite_preimage_componentOverlap`: the overlap meets each component of a Noetherian scheme of
  dimension at most one in finitely many points.

## References

* [EGA, IV 13.1.2]
* [Stacks, Tag 09NX]
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.Topology.Irreducible

universe u

namespace DCAG.AmpleReducedDimensionOne

variable (X : Scheme.{u})

/-- An irreducible component of `X` as a closed subset. -/
abbrev componentCloseds (C : irreducibleComponents X) : Closeds X :=
  ⟨C.1, isClosed_of_mem_irreducibleComponents C.1 C.2⟩

/-- An irreducible component of `X` with its reduced structure of a closed subscheme. See also
[EGA, IV 13.1.2]. -/
abbrev componentScheme (C : irreducibleComponents X) : Scheme.{u} :=
  (Scheme.IdealSheafData.vanishingIdeal
    ⟨C.1, isClosed_of_mem_irreducibleComponents C.1 C.2⟩).subscheme

/-- The closed immersion of an irreducible component. -/
abbrev componentι (C : irreducibleComponents X) : componentScheme X C ⟶ X :=
  (Scheme.IdealSheafData.vanishingIdeal
    ⟨C.1, isClosed_of_mem_irreducibleComponents C.1 C.2⟩).subschemeι

/-- The range of the inclusion of an irreducible component is the component. -/
theorem range_componentι (C : irreducibleComponents X) :
    Set.range (componentι X C).base = (C : Set X) :=
  (Scheme.IdealSheafData.range_subschemeι _).trans
    (Scheme.IdealSheafData.coe_support_vanishingIdeal _)

/-- Every point is on an irreducible component. -/
theorem exists_componentι_eq (x : X) :
    ∃ (C : irreducibleComponents X) (z : componentScheme X C), componentι X C z = x := by
  obtain ⟨z, hz⟩ := (range_componentι X ⟨_, irreducibleComponent_mem_irreducibleComponents x⟩).ge
    mem_irreducibleComponent
  exact ⟨_, z, hz⟩

/-- The set of points that are on more than one irreducible component. -/
def componentOverlap : Set X :=
  (disjointLocus (Subtype.val : irreducibleComponents X → Set X))ᶜ

/-- In a Noetherian scheme of dimension at most one, only finitely many points of an irreducible
component are on other components. -/
theorem finite_preimage_componentOverlap [AlgebraicGeometry.IsNoetherian X]
    (hdim : topologicalKrullDim X ≤ 1) (C : irreducibleComponents X) :
    ((componentι X C).base ⁻¹' componentOverlap X).Finite :=
  (DCAG.ComponentIntersection.finite_compl_disjointLocus_irreducibleComponents X hdim).preimage
    (componentι X C).isClosedEmbedding.injective.injOn

/-- A point of an irreducible component that is on another component is in the overlap. -/
theorem mem_componentOverlap_of_mem_range {C D : irreducibleComponents X}
    (h : C ≠ D) (z : componentScheme X C)
    (hz : componentι X C z ∈ Set.range (componentι X D).base) :
    componentι X C z ∈ componentOverlap X := fun hmem ↦
  hmem C D h ⟨(range_componentι X C).le ⟨z, rfl⟩, (range_componentι X D).le hz⟩

/-- A point outside the overlap is on exactly one irreducible component. -/
theorem existsUnique_mem_of_notMem_componentOverlap {x : X} (hx : x ∉ componentOverlap X) :
    ∃! C : irreducibleComponents X, x ∈ (C : Set X) :=
  ⟨⟨_, irreducibleComponent_mem_irreducibleComponents x⟩, mem_irreducibleComponent, fun D hD ↦
    by_contra fun hne ↦ not_not.mp hx D _ hne ⟨hD, mem_irreducibleComponent⟩⟩

end DCAG.AmpleReducedDimensionOne
