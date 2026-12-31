/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChowNoetherian/DenseAffineCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import SchemeTheory.PropertiesOfSchemes.GenericPoints

/-!
# A finite affine open cover of a Noetherian scheme with dense intersection

## Main definitions

* `AlgebraicGeometry.genericPointOfComponent`: the generic point of an irreducible component

## Main results

* `AlgebraicGeometry.exists_affineOpen_mem_and_genericPoints`: a point of a Noetherian scheme and
  all generic points lie in a common affine open.
* `AlgebraicGeometry.exists_finite_dense_affine_open_cover`: a Noetherian scheme has a finite affine
  open cover whose intersection contains a dense open.

## References

* [Stacks Project, Tag 0200](https://stacks.math.columbia.edu/tag/0200)
* [Stacks Project, Tag 01ZX](https://stacks.math.columbia.edu/tag/01ZX)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

universe u

/-- The generic point of an irreducible component of a scheme. -/
noncomputable def genericPointOfComponent {X : Scheme.{u}} (Z : irreducibleComponents X) : X :=
  Z.2.1.genericPoint

/-- The point `genericPointOfComponent Z` is a generic point of `Z`. -/
theorem genericPointOfComponent_isGeneric {X : Scheme.{u}} (Z : irreducibleComponents X) :
    IsGenericPoint (genericPointOfComponent Z) (Z : Set X) :=
  Z.2.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ Z.2)

/-- Every point of a Noetherian scheme has an affine open neighbourhood that contains the generic
points of all irreducible components. -/
@[sga "3 VIA 3.2.1" "more general"]
theorem exists_affineOpen_mem_and_genericPoints {X : Scheme.{u}} [IsNoetherian X] (x : X) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
      ∀ Z : irreducibleComponents X, genericPointOfComponent Z ∈ U := by
  classical
  let : Finite (irreducibleComponents X) := finite_irreducibleComponents_of_isNoetherian
  let : Fintype (irreducibleComponents X) := Fintype.ofFinite _
  let n := Fintype.card (irreducibleComponents X)
  let e : Fin n ≃ irreducibleComponents X := (Fintype.equivFin _).symm
  let Z : Fin n → Set X := fun i ↦ (e i : Set X)
  have hZ (i) : Z i ∈ irreducibleComponents X := (e i).2
  have hinj : Function.Injective Z := fun i j hij ↦ e.injective (Subtype.ext hij)
  let η : Fin n → X := fun i ↦ genericPointOfComponent (e i)
  have hη (i) : IsGenericPoint (η i) (Z i) := genericPointOfComponent_isGeneric (e i)
  obtain ⟨U, hU, hxU, hηU⟩ :=
    exists_affineOpen_mem_of_genericPoints_irreducibleComponents X Z hZ hinj η hη x
  exact ⟨U, hU, hxU, fun W ↦ by simpa [η, e] using hηU (Fintype.equivFin _ W)⟩

/-- A point in each of finitely many opens lies in their intersection. -/
private theorem mem_finsetInf_of_mem_each {X : Scheme.{u}} (G : Finset X.Opens) (x : X)
    (hx : ∀ W ∈ G, x ∈ W) : x ∈ G.inf id := by
  classical
  induction G using Finset.induction_on with
  | empty => simp
  | @insert W G hW ih =>
      rw [Finset.inf_insert]
      exact ⟨hx W (Finset.mem_insert_self _ _),
        ih (fun Z hZ ↦ hx Z (Finset.mem_insert_of_mem hZ))⟩

/-- A Noetherian scheme has a finite cover by affine opens and a dense open contained in all of
them. -/
@[sga "3 VIA 3.2.1" "more general"]
theorem exists_finite_dense_affine_open_cover {X : Scheme.{u}} [IsNoetherian X] :
    ∃ (F : Finset X.Opens) (U : X.Opens),
      (∀ V ∈ F, IsAffineOpen V) ∧ (∀ x : X, ∃ V ∈ F, x ∈ V) ∧
        (∀ V ∈ F, U ≤ V) ∧ Dense (U : Set X) := by
  classical
  let V : X → X.Opens := fun x ↦ Classical.choose (exists_affineOpen_mem_and_genericPoints x)
  have hV (x : X) : IsAffineOpen (V x) ∧ x ∈ V x ∧
      ∀ Z : irreducibleComponents X, genericPointOfComponent Z ∈ V x :=
    Classical.choose_spec (exists_affineOpen_mem_and_genericPoints x)
  obtain ⟨t, ht⟩ := (isCompact_univ : IsCompact (Set.univ : Set X)).elim_finite_subcover
    (fun x ↦ (V x : Set X)) (fun x ↦ (V x).2)
    (fun x _ ↦ Set.mem_iUnion.2 ⟨x, (hV x).2.1⟩)
  refine ⟨t.image V, (t.image V).inf id, ?_, ?_, fun W hW ↦ Finset.inf_le hW, ?_⟩
  · exact Finset.forall_mem_image.2 fun x _ ↦ (hV x).1
  · intro x
    obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    exact ⟨V y, Finset.mem_image.mpr ⟨y, hyt, rfl⟩, hxy⟩
  · have hgeneric (Z : irreducibleComponents X) :
        genericPointOfComponent Z ∈ (t.image V).inf id :=
      mem_finsetInf_of_mem_each _ _ (Finset.forall_mem_image.2 fun x _ ↦ (hV x).2.2 Z)
    rw [dense_iff_closure_eq]
    refine Set.eq_univ_iff_forall.2 fun x ↦ ?_
    obtain ⟨Z, hZ, hxZ⟩ := Set.mem_sUnion.1
      (by simp [sUnion_irreducibleComponents] : x ∈ ⋃₀ irreducibleComponents X)
    have hsingleton : ({genericPointOfComponent ⟨Z, hZ⟩} : Set X) ⊆
        (((t.image V).inf id : X.Opens) : Set X) :=
      Set.singleton_subset_iff.mpr (hgeneric ⟨Z, hZ⟩)
    have hcl : closure ({genericPointOfComponent ⟨Z, hZ⟩} : Set X) = Z :=
      (genericPointOfComponent_isGeneric ⟨Z, hZ⟩).def
    exact (hcl ▸ closure_mono hsingleton : Z ⊆ closure _) hxZ

end AlgebraicGeometry
