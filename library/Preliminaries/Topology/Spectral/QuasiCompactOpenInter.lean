/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Spectral/QuasiCompactOpenInter.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; the proofs.
-/
module

public import Preliminaries.Topology.Spectral.ConstructiblyClosed
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Intersections of quasi-compact opens in a spectral space

Let `W` be a subset of a spectral space. If `W` is the intersection of a directed family of
quasi-compact opens, it is quasi-compact and stable under generalization. A subset with these two
properties is a spectral space, and every open that contains `W` contains a member of the family.

## Main definitions

* `SpectralSubset.generalizationsOf`: the generalizations of the points of a subset.
* `SpectralSubset.IsStableCompact`: the subset is quasi-compact and stable under generalization.
* `SpectralSubset.IsGeneralizationsOfCompact`: it consists of the generalizations of the points of a
  quasi-compact subset.
* `SpectralSubset.IsInterCompactOpen`, `SpectralSubset.IsDirectedInterCompactOpen`: it is the
  intersection of quasi-compact opens, or of a directed family of them.

## Main results

* `SpectralSubset.isStableCompact_of_isDirectedInterCompactOpen`: a directed intersection of
  quasi-compact opens is quasi-compact and stable under generalization.
* `SpectralSubset.isInterCompactOpen_of_isGeneralizationsOfCompact`: the generalizations of the
  points of a quasi-compact subset form an intersection of quasi-compact opens.
* `SpectralSubset.spectralSpace_of_isStableCompact`: a quasi-compact subset stable under
  generalization is a spectral space.
* `SpectralSubset.exists_subset_of_subset_isOpen`: an open that contains a directed intersection of
  quasi-compact opens contains one of them.

## References

* [Stacks Project, Tag 0A31](https://stacks.math.columbia.edu/tag/0A31)
-/

@[expose] public section

open Topology

universe u

namespace SpectralSubset

variable {X : Type u} [TopologicalSpace X]

/-- The set of points that specialize to a point of `E`. -/
@[ega "I 2.4.2" "more general"]
def generalizationsOf (E : Set X) : Set X := { x | ∃ y ∈ E, x ⤳ y }

/-- The subset `W` is quasi-compact and stable under generalization. -/
def IsStableCompact (W : Set X) : Prop :=
  IsCompact W ∧ StableUnderGeneralization W

/-- The subset `W` consists of the generalizations of the points of a quasi-compact subset. -/
def IsGeneralizationsOfCompact (W : Set X) : Prop :=
  ∃ E : Set X, IsCompact E ∧ W = generalizationsOf E

/-- The subset `W` is an intersection of quasi-compact opens. -/
def IsInterCompactOpen (W : Set X) : Prop :=
  ∃ (S : Set (Set X)), W = ⋂₀ S ∧ ∀ s ∈ S, IsOpen s ∧ IsCompact s

/-- The subset `W` is the intersection of a nonempty family of quasi-compact opens, two of which
always contain a third. -/
def IsDirectedInterCompactOpen (W : Set X) : Prop :=
  ∃ (I : Type u) (_ : Nonempty I) (U : I → Set X),
    (∀ i, IsOpen (U i) ∧ IsCompact (U i)) ∧
    W = ⋂ i, U i ∧
    (∀ i j, ∃ k, U k ⊆ U i ∩ U j)

/-- A directed intersection of quasi-compact opens of a spectral space is quasi-compact and stable
under generalization. -/
lemma isStableCompact_of_isDirectedInterCompactOpen [SpectralSpace X] (W : Set X) :
    IsDirectedInterCompactOpen W → IsStableCompact W := by
  rintro ⟨I, -, U, hU, rfl, -⟩
  have h : IsClosed[constructibleTopology X] (⋂ i, U i) :=
    @isClosed_iInter X I (constructibleTopology X) U fun i ↦
      (hU i).2.isClosed_constructibleTopology_of_isOpen (hU i).1
  exact ⟨h.isCompact_of_constructibleTopology,
    stableUnderGeneralization_iInter U fun i ↦ (hU i).1.stableUnderGeneralization⟩

/-- A subset stable under generalization contains all generalizations of its points. -/
private lemma generalizationsOf_eq_self {W : Set X} (hW_gen : StableUnderGeneralization W) :
    generalizationsOf W = W :=
  Set.ext fun x ↦ ⟨fun ⟨_, hy, hxy⟩ ↦ hW_gen hxy hy, fun hx ↦ ⟨x, hx, specializes_refl x⟩⟩

/-- The generalizations of the points of a quasi-compact `E` form the intersection of the
quasi-compact opens that contain `E`. -/
private lemma generalizationsOf_eq_sInter [SpectralSpace X] {E : Set X} (hE : IsCompact E) :
    generalizationsOf E = ⋂₀ {U | IsOpen U ∧ IsCompact U ∧ E ⊆ U} := by
  ext x
  simp only [Set.mem_sInter, Set.mem_ofPred_eq, generalizationsOf]
  refine ⟨fun ⟨y, hy_E, hxy⟩ U ⟨hU_open, _, hEU⟩ ↦ hxy.mem_open hU_open (hEU hy_E),
    fun hx ↦ by_contra fun h_not ↦ ?_⟩
  obtain ⟨U, hUc, hUo, hEU, hU⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
    hE isClosed_closure.isOpen_compl
    fun y hy hy_cl ↦ h_not ⟨y, hy, specializes_iff_mem_closure.mpr hy_cl⟩
  exact hU (hx U ⟨hUo, hUc, hEU⟩) (subset_closure rfl)

/-- The generalizations of the points of a quasi-compact subset of a spectral space form an
intersection of quasi-compact opens. -/
lemma isInterCompactOpen_of_isGeneralizationsOfCompact [SpectralSpace X] (W : Set X) :
    IsGeneralizationsOfCompact W → IsInterCompactOpen W := by
  rintro ⟨E, hE_compact, rfl⟩
  exact ⟨_, generalizationsOf_eq_sInter hE_compact, fun s hs ↦ ⟨hs.1, hs.2.1⟩⟩

/-- A quasi-compact subset of a spectral space that is stable under generalization is closed in the
constructible topology. -/
lemma IsStableCompact.isClosed_constructibleTopology [SpectralSpace X] {W : Set X}
    (hW : IsStableCompact W) : IsClosed[constructibleTopology X] W := by
  rw [← generalizationsOf_eq_self hW.2, generalizationsOf_eq_sInter hW.1]
  exact @isClosed_sInter X (constructibleTopology X) _ fun U ⟨hUo, hUc, _⟩ ↦
    hUc.isClosed_constructibleTopology_of_isOpen hUo

/-- A quasi-compact subset of a spectral space that is stable under generalization is a spectral
space. -/
@[stacks 0A31 "conclusion (a): W is spectral", sga "4 IV 9.1.11" "9.1.11 g), special case"]
theorem spectralSpace_of_isStableCompact [SpectralSpace X] (W : Set X) (h : IsStableCompact W) :
    SpectralSpace W :=
  spectralSpace_of_isClosed_constructibleTopology W h.isClosed_constructibleTopology

/-- An open subset `V` of a spectral space that contains the intersection of a directed family of
quasi-compact opens contains a member of the family. -/
@[stacks 0A31 "conclusion (c): some U_i ⊆ V"]
theorem exists_subset_of_subset_isOpen [SpectralSpace X]
    {I : Type*} [Nonempty I] (U : I → Set X)
    (hU : ∀ i, IsOpen (U i) ∧ IsCompact (U i))
    (hdir : ∀ i j, ∃ k, U k ⊆ U i ∩ U j)
    (W : Set X) (hWeq : W = ⋂ i, U i)
    (V : Set X) (hVopen : IsOpen V) (hWV : W ⊆ V) :
    ∃ i, U i ⊆ V := by
  subst hWeq
  by_contra habs
  obtain ⟨x, hx⟩ := nonempty_iInter_inter_of_isClosed_constructibleTopology U
    (fun i ↦ (hU i).1) (fun i ↦ (hU i).2)
    (fun i j ↦ (hdir i j).imp fun _ hk ↦ Set.subset_inter_iff.mp hk)
    hVopen.isClosed_compl.isClosed_constructibleTopology
    fun i ↦ Set.not_subset.mp fun h ↦ habs ⟨i, h⟩
  have hx' := Set.mem_iInter.mp hx
  exact (hx' (Classical.arbitrary I)).2 (hWV (Set.mem_iInter.2 fun i ↦ (hx' i).1))

end SpectralSubset
