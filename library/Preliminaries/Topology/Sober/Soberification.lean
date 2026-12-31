/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sober/Soberification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sober
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The soberification of a topological space

The points of the soberification of `X` are the irreducible closed subsets of `X`. Its open subsets
are the sets of irreducible closed subsets that meet an open `U` of `X`, and `x ↦ closure {x}` is a
continuous map to it.

## Main definitions

* `Soberification`: the space of irreducible closed subsets of `X`.
* `Soberification.openOf`: the irreducible closed subsets that meet a given subset.
* `Soberification.c`: the map `x ↦ closure {x}`.
* `Soberification.openEquiv`: the bijection between the open subsets of the soberification and those
  of `X`.

## Main results

* `Soberification.quasiSober`, `Soberification.t0Space`: the soberification is sober.

## References

* [Stacks Project, Tag 0A2N](https://stacks.math.columbia.edu/tag/0A2N)
-/

@[expose] public section

universe u v

open Set TopologicalSpace

variable (X : Type u) [TopologicalSpace X]

/-- The irreducible closed subsets of `X`, as the points of the soberification. -/
@[sga "4 IV 4.2.1", sga "4 IV 7.1" "partial"]
structure Soberification where
  /-- The underlying set. -/
  carrier : Set X
  /-- The carrier is irreducible. -/
  isIrreducible' : IsIrreducible carrier
  /-- The carrier is closed. -/
  isClosed' : IsClosed carrier

namespace Soberification

variable {X}

/-- Two points of the soberification are equal if their underlying sets are. -/
@[ext] lemma ext {Z W : Soberification X} (h : Z.carrier = W.carrier) : Z = W := by
  cases Z; cases W; cases h; rfl

/-- The underlying set of a point of the soberification is nonempty. -/
lemma nonempty_carrier (Z : Soberification X) : Z.carrier.Nonempty :=
    Z.isIrreducible'.nonempty

/-- The set of irreducible closed subsets of `X` that meet `U`. -/
@[sga "4 IV 4.2.1"]
def openOf (U : Set X) : Set (Soberification X) := {Z | (Z.carrier ∩ U).Nonempty}

/-- An irreducible closed subset does not lie in `openOf U` if and only if it is contained in the
complement of `U`. -/
lemma notMem_openOf_iff {U : Set X} {Z : Soberification X} :
    Z ∉ openOf U ↔ Z.carrier ⊆ Uᶜ :=
  ⟨fun h x hx hxU ↦ h ⟨x, hx, hxU⟩, fun h ⟨_, hx, hxU⟩ ↦ h hx hxU⟩

/-- The complement of `openOf U` consists of the irreducible closed subsets of the complement of
`U`. -/
lemma compl_openOf (U : Set X) :
    (openOf U)ᶜ = {Z : Soberification X | Z.carrier ⊆ Uᶜ} :=
  Set.ext fun _ ↦ notMem_openOf_iff

/-- Every irreducible closed subset meets the whole space. -/
@[simp] lemma openOf_univ : openOf (Set.univ : Set X) = Set.univ := by
  ext Z
  simp only [openOf, inter_univ, mem_ofPred_eq, mem_univ, iff_true]
  exact Z.nonempty_carrier

/-- An irreducible closed subset meets the intersection of two opens if and only if it meets both.
-/
lemma openOf_inter (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) :
    openOf (U ∩ V) = openOf U ∩ openOf V := by
  ext Z
  refine ⟨fun ⟨x, hxZ, hxU, hxV⟩ ↦ ⟨⟨x, hxZ, hxU⟩, ⟨x, hxZ, hxV⟩⟩, ?_⟩
  rintro ⟨hU', hV'⟩
  exact Z.isIrreducible'.isPreirreducible U V hU hV hU' hV'

/-- The map `openOf` commutes with unions. -/
lemma openOf_iUnion {ι : Sort*} (U : ι → Set X) :
    openOf (⋃ i, U i) = ⋃ i, openOf (U i) := by
  ext Z
  simp [openOf, Set.inter_iUnion]

/-- The topology of the soberification: the open sets are the `openOf U` for `U` open in `X`. -/
@[sga "4 IV 4.2.1"]
instance topologicalSpace : TopologicalSpace (Soberification X) where
  IsOpen V := ∃ U : Set X, IsOpen U ∧ V = openOf U
  isOpen_univ := ⟨Set.univ, isOpen_univ, openOf_univ.symm⟩
  isOpen_inter := by
    rintro V W ⟨U, hU, rfl⟩ ⟨U', hU', rfl⟩
    exact ⟨U ∩ U', hU.inter hU', (openOf_inter U U' hU hU').symm⟩
  isOpen_sUnion := by
    intro S hS
    choose U hU hUeq using hS
    refine ⟨⋃ (V : S), U V V.2, isOpen_iUnion (fun V ↦ hU V V.2), ?_⟩
    rw [openOf_iUnion]
    ext Z
    simp only [mem_sUnion, mem_iUnion]
    refine ⟨fun ⟨V, hVS, hZ⟩ ↦ ⟨⟨V, hVS⟩, ?_⟩, fun ⟨V, hZ⟩ ↦ ⟨V.1, V.2, ?_⟩⟩
    · rwa [← hUeq V hVS]
    · rwa [hUeq V.1 V.2]

/-- The set `openOf U` is open for `U` open in `X`. -/
@[sga "4 IV 4.2.1" "U′ is open"]
lemma isOpen_openOf {U : Set X} (hU : IsOpen U) : IsOpen (openOf U) := ⟨U, hU, rfl⟩

/-- The canonical map from `X` to its soberification, `x ↦ closure {x}`. -/
@[sga "4 IV 4.2.1"]
def c (x : X) : Soberification X :=
  { carrier := closure ({x} : Set X)
    isIrreducible' := isIrreducible_singleton.closure
    isClosed' := isClosed_closure }

/-- The underlying set of `c x` is `closure {x}`. -/
@[simp] lemma c_carrier (x : X) : (c x).carrier = closure ({x} : Set X) := rfl

/-- The map `c` sends the points of `U` to `openOf U`. -/
lemma c_mem_openOf {U : Set X} {x : X} (hx : x ∈ U) : c x ∈ openOf U :=
  ⟨x, subset_closure rfl, hx⟩

/-- The preimage of `openOf U` under `c` is `U`, for `U` open in `X`. -/
@[sga "4 IV 4.2.1" "φ⁻¹(U′) = U"]
lemma c_preimage_openOf (U : Set X) (hU : IsOpen U) : c ⁻¹' (openOf U) = U := by
  ext x
  simp only [openOf, mem_preimage, mem_ofPred_eq, c_carrier]
  refine ⟨?_, fun hx ↦ ⟨x, subset_closure rfl, hx⟩⟩
  rintro ⟨y, hyc, hyU⟩
  rw [mem_closure_iff] at hyc
  obtain ⟨z, hzU, rfl⟩ := hyc U hU hyU
  exact hzU

/-- For `U` open in `X`, the point `c x` lies in `openOf U` if and only if `x` lies in `U`. -/
lemma c_mem_openOf_iff {U : Set X} (hU : IsOpen U) {x : X} : c x ∈ openOf U ↔ x ∈ U :=
  Set.ext_iff.mp (c_preimage_openOf U hU) x

/-- The canonical map from `X` to its soberification is continuous. -/
@[sga "4 IV 4.2.1" "continuity of φ"]
lemma continuous_c : Continuous (c : X → Soberification X) := by
  rw [continuous_def]
  rintro V ⟨U, hU, rfl⟩
  rwa [c_preimage_openOf U hU]

/-- The closure of a point `Z` of the soberification consists of the irreducible closed subsets of
`Z`. -/
lemma closure_singleton (Z : Soberification X) :
    closure ({Z} : Set (Soberification X)) = {W : Soberification X | W.carrier ⊆ Z.carrier} := by
  ext W
  rw [mem_closure_iff]
  simp only [mem_ofPred_eq]
  refine ⟨fun hW ↦ ?_, fun hWZ V hV hWV ↦ ?_⟩
  · by_contra hWnsub
    obtain ⟨x, hxW, hxZ⟩ := Set.not_subset.mp hWnsub
    obtain ⟨Z', hZ'mem, hZ'eq⟩ :=
      hW _ (isOpen_openOf Z.isClosed'.isOpen_compl) ⟨x, hxW, hxZ⟩
    rw [mem_singleton_iff] at hZ'eq
    exact notMem_openOf_iff.mpr (by simp) (hZ'eq ▸ hZ'mem)
  · refine ⟨Z, ?_, rfl⟩
    obtain ⟨U, -, rfl⟩ := hV
    obtain ⟨x, hxW, hxU⟩ := hWV
    exact ⟨x, hWZ hxW, hxU⟩

/-- If the complement of `openOf U` is irreducible, so is the complement of `U`. -/
lemma isIrreducible_compl_of_isIrreducible_compl_openOf {U : Set X} (hU : IsOpen U)
    (hT : IsIrreducible ((openOf U)ᶜ : Set (Soberification X))) : IsIrreducible (Uᶜ : Set X) := by
  refine ⟨?_, fun V₁ V₂ hV₁ hV₂ ⟨z₁, hz₁, hz₁V₁⟩ ⟨z₂, hz₂, hz₂V₂⟩ ↦ ?_⟩
  · obtain ⟨W, hW⟩ := hT.nonempty
    obtain ⟨x, hx⟩ := W.nonempty_carrier
    exact ⟨x, notMem_openOf_iff.mp hW hx⟩
  · obtain ⟨W, hW, hWV₁, hWV₂⟩ :=
      hT.isPreirreducible _ _ (isOpen_openOf hV₁) (isOpen_openOf hV₂)
        ⟨c z₁, fun h ↦ hz₁ ((c_mem_openOf_iff hU).mp h), c_mem_openOf hz₁V₁⟩
        ⟨c z₂, fun h ↦ hz₂ ((c_mem_openOf_iff hU).mp h), c_mem_openOf hz₂V₂⟩
    obtain ⟨w, hw, hw₁, hw₂⟩ :=
      W.isIrreducible'.isPreirreducible V₁ V₂ hV₁ hV₂ hWV₁ hWV₂
    exact ⟨w, notMem_openOf_iff.mp hW hw, hw₁, hw₂⟩

/-- The soberification is quasi-sober. -/
@[sga "4 IV 4.2.1" "partial"]
instance quasiSober : QuasiSober (Soberification X) where
  sober := by
    intro T hT hTcl
    obtain ⟨U, hU, hUeq⟩ := hTcl.isOpen_compl
    have hT_eq : T = (openOf U)ᶜ := by rw [← hUeq, compl_compl]
    subst hT_eq
    refine ⟨⟨Uᶜ, isIrreducible_compl_of_isIrreducible_compl_openOf hU hT, hU.isClosed_compl⟩, ?_⟩
    rw [compl_openOf]
    exact closure_singleton _

/-- The soberification is a Kolmogorov space. -/
@[sga "4 IV 4.2.1" "partial"]
instance t0Space : T0Space (Soberification X) := by
  refine ⟨fun Z W h ↦ ext ?_⟩
  rw [inseparable_iff_closure_eq, closure_singleton, closure_singleton, Set.ext_iff] at h
  simp only [mem_ofPred_eq] at h
  exact Set.Subset.antisymm ((h Z).mp subset_rfl) ((h W).mpr subset_rfl)

/-- The bijection `V ↦ c⁻¹(V)` between the open subsets of the soberification and those of `X`. -/
@[sga "4 IV 4.2.1" "partial"]
def openEquiv : TopologicalSpace.Opens (Soberification X) ≃ TopologicalSpace.Opens X where
  toFun V :=
    { carrier := c ⁻¹' V.carrier
      is_open' := V.is_open'.preimage continuous_c }
  invFun U := ⟨openOf U.carrier, isOpen_openOf U.is_open'⟩
  left_inv V := by
    apply TopologicalSpace.Opens.ext
    rcases V with ⟨V, hV⟩
    rcases hV with ⟨U, hU, rfl⟩
    exact congrArg openOf (c_preimage_openOf U hU)
  right_inv U := TopologicalSpace.Opens.ext (c_preimage_openOf U.carrier U.is_open')

/-- The open of `X` corresponding to `V` is the preimage `c ⁻¹' V`. -/
@[simp] lemma openEquiv_apply (V : TopologicalSpace.Opens (Soberification X)) :
    (openEquiv V : Set X) = c ⁻¹' (V : Set (Soberification X)) := rfl

/-- The open of `Soberification X` corresponding to `U` is `openOf U`. -/
@[simp] lemma openEquiv_symm_apply (U : TopologicalSpace.Opens X) :
    (openEquiv.symm U : Set (Soberification X)) = openOf (U : Set X) := rfl

/-- The bijection `openEquiv` commutes with intersections. -/
lemma openEquiv_inf (V W : TopologicalSpace.Opens (Soberification X)) :
    openEquiv (V ⊓ W) = openEquiv V ⊓ openEquiv W :=
  TopologicalSpace.Opens.ext (by simp)

end Soberification
