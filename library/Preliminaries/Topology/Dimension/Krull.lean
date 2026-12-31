/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Dimension/Krull.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Topology.KrullDimension
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Krull dimension of a topological space, and at a point

The dimension of `X` is Mathlib's `topologicalKrullDim`.

## Main definitions

* `topologicalKrullDimAt`: the dimension of `X` at a point, the least dimension of an open
  neighbourhood.

## Main results

* `topologicalKrullDim_eq_bot_iff_isEmpty`: `dim X = -∞` exactly when `X` is empty.
* `topologicalKrullDimAt_isLeast`: the infimum that defines the dimension at a point is attained.

## References

* [Stacks Project, Tag 0055](https://stacks.math.columbia.edu/tag/0055)
-/

@[expose] public section

open TopologicalSpace

variable (X : Type*) [TopologicalSpace X]

/-- A nonempty space has an irreducible closed subset, namely a point closure. -/
private theorem nonempty_irreducibleCloseds_of_nonempty [Nonempty X] :
    Nonempty (IrreducibleCloseds X) :=
  ⟨⟨closure {Classical.arbitrary X}, isIrreducible_singleton.closure, isClosed_closure⟩⟩

/-- The Krull dimension of `X` is `-∞` exactly when `X` is empty. -/
@[stacks 0055 "(3)"]
theorem topologicalKrullDim_eq_bot_iff_isEmpty :
    topologicalKrullDim X = ⊥ ↔ IsEmpty X := by
  rw [topologicalKrullDim, Order.krullDim_eq_bot_iff]
  exact ⟨fun h ↦ ⟨fun x ↦ have : Nonempty X := ⟨x⟩
      h.elim (nonempty_irreducibleCloseds_of_nonempty X).some⟩,
    fun h ↦ ⟨fun S ↦ h.elim S.isIrreducible.nonempty.choose⟩⟩

/-- The Krull dimension of `X` at a point `x`: the infimum of the Krull dimensions of the open
neighbourhoods of `x`. -/
@[stacks 0055 "(4)", ega "0 14.1.2" "dim_x formula", sga "3 VIB 1.5", sga "7 XV 1.2",
  sga "1 II 5.9"]
noncomputable def topologicalKrullDimAt (x : X) : WithBot ℕ∞ :=
  ⨅ U : {U : Set X // x ∈ U ∧ IsOpen U}, topologicalKrullDim (↥U.val)

/-- The Krull dimension of a space at a point is nonnegative. -/
theorem topologicalKrullDimAt_nonneg {X : Type*} [TopologicalSpace X] (x : X) :
    (0 : WithBot ℕ∞) ≤ topologicalKrullDimAt X x := by
  rw [topologicalKrullDimAt]
  refine le_iInf fun U ↦ ?_
  have : Nonempty ↥U.val := ⟨⟨x, U.prop.1⟩⟩
  have := nonempty_irreducibleCloseds_of_nonempty ↥U.val
  simpa [topologicalKrullDim] using Order.krullDim_nonneg

/-- `topologicalKrullDimAt X x` is the least of the Krull dimensions of the open neighbourhoods of
`x`. -/
@[stacks 0055 "(4)", ega "0 14.1.2" "dim_x(X)=inf_U dim(U)", sga "3 VIB 1.5" "partial"]
theorem topologicalKrullDimAt_isLeast (x : X) :
    IsLeast
      {d : WithBot ℕ∞ |
        ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ d = topologicalKrullDim (↥U)}
      (topologicalKrullDimAt X x) := by
  set f : {U : Set X // x ∈ U ∧ IsOpen U} → WithBot ℕ∞ :=
    fun U ↦ topologicalKrullDim (↥U.val)
  have : Nonempty {U : Set X // x ∈ U ∧ IsOpen U} :=
    ⟨⟨Set.univ, Set.mem_univ x, isOpen_univ⟩⟩
  obtain ⟨i, hi⟩ := ciInf_mem f
  refine ⟨⟨i.val, i.prop.1, i.prop.2, by simpa [topologicalKrullDimAt, f] using hi.symm⟩, ?_⟩
  rintro d ⟨U, hxU, hU, rfl⟩
  exact iInf_le f ⟨U, hxU, hU⟩

/-- The dimension of a space at a point is at most the dimension of any open subset that contains
the point. -/
theorem topologicalKrullDimAt_le_of_isOpen {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) {x : X} (hx : x ∈ U) : topologicalKrullDimAt X x ≤ topologicalKrullDim U :=
  (topologicalKrullDimAt_isLeast X x).2 ⟨U, hx, hU, rfl⟩

/-- The Krull dimension of a nonempty space is nonnegative. -/
theorem topologicalKrullDim_nonneg {T : Type*} [TopologicalSpace T] [Nonempty T] :
    (0 : WithBot ℕ∞) ≤ topologicalKrullDim T :=
  have := nonempty_irreducibleCloseds_of_nonempty T
  Order.krullDim_nonneg

section NeBot

variable {X : Type*} [TopologicalSpace X]

/-- The dimension of a space at a point is never `⊥`. -/
theorem topologicalKrullDimAt_ne_bot (x : X) : topologicalKrullDimAt X x ≠ ⊥ := by
  obtain ⟨⟨U, hxU, _, hdim⟩, _⟩ := topologicalKrullDimAt_isLeast X x
  intro hbot
  exact ((topologicalKrullDim_eq_bot_iff_isEmpty (↥U)).mp (by rw [← hdim, hbot])).false ⟨x, hxU⟩

end NeBot

/-- The Krull dimension of a space at a point is at most the Krull dimension of the space. -/
theorem topologicalKrullDimAt_le_topologicalKrullDim {X : Type*} [TopologicalSpace X] (x : X) :
    topologicalKrullDimAt X x ≤ topologicalKrullDim X :=
  ((topologicalKrullDimAt_isLeast X x).2 ⟨Set.univ, Set.mem_univ x, isOpen_univ, rfl⟩).trans
    (topologicalKrullDim_subspace_le X Set.univ)

section Discrete

variable {X : Type*} [TopologicalSpace X]

/-- A nonempty discrete space has Krull dimension zero. -/
@[ega "0 14.1.12" "dim(X) = 0"]
theorem topologicalKrullDim_eq_zero_of_discreteTopology_nonempty
    [DiscreteTopology X] [Nonempty X] : topologicalKrullDim X = 0 := by
  have := nonempty_irreducibleCloseds_of_nonempty X
  exact le_antisymm (topologicalKrullDim_zero_of_discreteTopology X) Order.krullDim_nonneg

end Discrete

section Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The Krull dimension at a point does not increase along an embedding. -/
theorem topologicalKrullDimAt_le_of_isEmbedding {f : X → Y}
    (hf : Topology.IsEmbedding f) (x : X) :
    topologicalKrullDimAt X x ≤ topologicalKrullDimAt Y (f x) := by
  refine le_iInf fun V ↦ iInf_le_of_le ⟨f ⁻¹' V.1, V.2.1, V.2.2.preimage hf.continuous⟩ ?_
  let r : (f ⁻¹' V.1) → V.1 := fun z ↦ ⟨f z.1, z.2⟩
  exact (Topology.IsInducing.subtypeVal.of_comp_iff.mp
    (hf.isInducing.comp .subtypeVal) : Topology.IsInducing r).topologicalKrullDim_le

/-- Along an open embedding `f`, the Krull dimensions at `x` and at `f x` agree. -/
theorem Topology.IsOpenEmbedding.topologicalKrullDimAt_eq {f : X → Y} (hf : IsOpenEmbedding f)
    (x : X) : topologicalKrullDimAt Y (f x) = topologicalKrullDimAt X x := by
  refine le_antisymm
    (le_iInf fun U ↦ iInf_le_of_le ⟨f '' U.1, ⟨x, U.2.1, rfl⟩, hf.isOpenMap _ U.2.2⟩ ?_)
    (topologicalKrullDimAt_le_of_isEmbedding hf.isEmbedding x)
  exact (IsHomeomorph.topologicalKrullDim_eq _
    (hf.isEmbedding.homeomorphImage U.1).isHomeomorph).ge

/-- The Krull dimension at a point is a homeomorphism invariant. -/
theorem topologicalKrullDimAt_eq_of_homeomorph (e : X ≃ₜ Y) (x : X) :
    topologicalKrullDimAt X x = topologicalKrullDimAt Y (e x) :=
  (e.isOpenEmbedding.topologicalKrullDimAt_eq x).symm

end Homeomorph

section Subspace

variable {X : Type*} [TopologicalSpace X]

/-- The Krull dimension of a subspace is monotone in the subset. -/
@[ega "0 14.1.4" "more general"]
theorem topologicalKrullDim_le_of_subset {S T : Set X} (h : S ⊆ T) :
    topologicalKrullDim S ≤ topologicalKrullDim T :=
  (Topology.IsEmbedding.inclusion h).isInducing.topologicalKrullDim_le

/-- For `A ⊆ Y ⊆ X`, the dimension of `A` as a subspace of `Y` is its dimension as a subspace of
`X`. -/
theorem topologicalKrullDim_preimage_val (Y A : Set X) (hA : A ⊆ Y) :
    topologicalKrullDim ((Subtype.val : Y → X) ⁻¹' A) = topologicalKrullDim A :=
  let e : ((Subtype.val : Y → X) ⁻¹' A : Set Y) ≃ₜ (A : Set X) :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, hA y.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  e.isHomeomorph.topologicalKrullDim_eq

end Subspace
