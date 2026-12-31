/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/NowhereDenseFibres/Topology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.SetTheory.Cardinal.NatCard
public import Preliminaries.Topology.Dimension.ClosedSubsetDimension
public import Preliminaries.Topology.Dimension.Krull

/-!
# Irreducible components of topological spaces

## Main results

* `exists_mem_genericPoints_of_not_isNowhereDense`: a closed subset of a sober space which is not
  nowhere dense contains the generic point of an irreducible component.
* `IsGenericPoint.mem_of_isOpen_of_nonempty`: a generic point of the space lies in every nonempty
  open subset.
* `topologicalKrullDim_coe_eq_height`: the dimension of an irreducible closed subset is its height
  in the lattice of irreducible closed subsets.
* `topologicalKrullDim_coe_lt_coe_of_lt`: dimension is strictly monotone on irreducible closed
  subsets of finite dimension.
* `card_le_ncard_irreducibleComponents_of_isClosed_cover`,
  `encard_irreducibleComponents_le_of_isClosed_cover`: bounds for the number of irreducible
  components of a space covered by finitely many closed subsets.
* `reflTransGen_inter_nonempty_of_isClosed_cover`: the members of a finite closed cover of a
  connected space are joined by chains.
-/

@[expose] public section

open TopologicalSpace

section GenericPoints

variable {T : Type*} [TopologicalSpace T]

/-- A closed subset of a sober space which is not nowhere dense contains the generic point of an
irreducible component of the whole space. -/
theorem exists_mem_genericPoints_of_not_isNowhereDense [QuasiSober T]
    {A : Set T} (hA : IsClosed A) (hnd : ¬ IsNowhereDense A) :
    ∃ x : T, x ∈ A ∧ x ∈ genericPoints T := by
  have hne : interior A ≠ ∅ := fun he ↦ hnd (by rw [IsNowhereDense, hA.closure_eq]; exact he)
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  let C : irreducibleComponents T :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  let g : genericPoints T := genericPoints.ofComponent C
  have hcl : x ∈ closure ({g.1} : Set T) := by
    rw [genericPoints.isGenericPoint_ofComponent C]
    exact mem_irreducibleComponent
  exact ⟨g.1, interior_subset
    ((specializes_iff_mem_closure.mpr hcl).mem_open isOpen_interior hx), g.2⟩

/-- A generic point of the whole space lies in every nonempty open subset. -/
@[ega "0 2.1.4" "partial"]
theorem IsGenericPoint.mem_of_isOpen_of_nonempty {η : T} (hη : IsGenericPoint η Set.univ)
    {U : Set T} (hU : IsOpen U) (hne : U.Nonempty) : η ∈ U :=
  (hη.mem_open_set_iff hU).2 (by simpa using hne)

/-- A generic point of the whole space lies in every dense open subset. -/
theorem IsGenericPoint.mem_of_isOpen_of_dense {η : T} (hη : IsGenericPoint η Set.univ)
    {U : Set T} (hU : IsOpen U) (hd : Dense U) : η ∈ U :=
  have : Nonempty T := ⟨η⟩
  hη.mem_of_isOpen_of_nonempty hU hd.nonempty

end GenericPoints

section Dimension

variable {T : Type*} [TopologicalSpace T]

/-- The irreducible closed subsets of `T` contained in `Z`, as irreducible closed subsets of `Z`. -/
private def iicEmbeddingIrreducibleCloseds (Z : IrreducibleCloseds T) :
    Set.Iic Z ↪o IrreducibleCloseds (Z : Set T) :=
  OrderEmbedding.ofMapLEIff
    (fun W ↦ ⟨Subtype.val ⁻¹' (W.1 : Set T),
      isIrreducible_preimage_subtypeVal W.1.isIrreducible W.2,
      W.1.isClosed.preimage continuous_subtype_val⟩)
    (fun A _ ↦ ⟨fun h x hx ↦ h (show (⟨x, A.2 hx⟩ : (Z : Set T)) ∈ _ from hx),
      fun h _ hx ↦ h hx⟩)

/-- The irreducible closed subsets of `Z`, as irreducible closed subsets of `T`. -/
private def irreducibleClosedsEmbeddingIic (Z : IrreducibleCloseds T) :
    IrreducibleCloseds (Z : Set T) ↪o Set.Iic Z :=
  OrderEmbedding.ofMapLEIff
    (fun W : IrreducibleCloseds (Z : Set T) ↦
      ⟨⟨Subtype.val '' (W : Set (Z : Set T)),
        W.isIrreducible'.image _ continuous_subtype_val.continuousOn,
        Z.isClosed'.isClosedEmbedding_subtypeVal.isClosedMap _ W.isClosed'⟩,
        Set.image_subset_iff.mpr fun x _ ↦ x.2⟩)
    fun _ _ ↦ Set.image_subset_image_iff Subtype.val_injective

/-- The dimension of an irreducible closed subset is its height in the lattice of irreducible closed
subsets of the ambient space. -/
theorem topologicalKrullDim_coe_eq_height (Z : IrreducibleCloseds T) :
    topologicalKrullDim (Z : Set T) = (Order.height Z : WithBot ℕ∞) := by
  let e₁ := iicEmbeddingIrreducibleCloseds Z
  let e₂ := irreducibleClosedsEmbeddingIic Z
  rw [topologicalKrullDim]
  refine le_antisymm ?_ ?_
  · calc
      Order.krullDim (IrreducibleCloseds (Z : Set T)) ≤ Order.krullDim (Set.Iic Z) :=
        Order.krullDim_le_of_strictMono e₂ e₂.strictMono
      _ = (Order.height Z : WithBot ℕ∞) := (Order.height_eq_krullDim_Iic Z).symm
  · calc
      (Order.height Z : WithBot ℕ∞) = Order.krullDim (Set.Iic Z) :=
        Order.height_eq_krullDim_Iic Z
      _ ≤ Order.krullDim (IrreducibleCloseds (Z : Set T)) :=
        Order.krullDim_le_of_strictMono e₁ e₁.strictMono

/-- Dimension is strictly monotone on irreducible closed subsets of finite dimension. -/
theorem topologicalKrullDim_coe_lt_coe_of_lt (W C : IrreducibleCloseds T) (hWC : W < C)
    (hWdim : topologicalKrullDim (W : Set T) ≠ ⊤) :
    topologicalKrullDim (W : Set T) < topologicalKrullDim (C : Set T) := by
  rw [topologicalKrullDim_coe_eq_height W, topologicalKrullDim_coe_eq_height C]
  have hWheight : Order.height W < ⊤ := by
    by_contra h
    refine hWdim ?_
    rw [topologicalKrullDim_coe_eq_height W, show (Order.height W : WithBot ℕ∞) = ⊤ from ?_]
    rw [← WithBot.coe_top, WithBot.coe_inj]
    exact le_antisymm le_top (not_lt.mp h)
  exact_mod_cast Order.height_strictMono hWC hWheight

end Dimension

section Components

variable {T : Type*} [TopologicalSpace T] {ι : Type*} [Finite ι] {S : ι → Set T}

/-- An irreducible subset of a space covered by finitely many closed subsets lies in one of them. -/
private theorem IsIrreducible.exists_subset_of_isClosed_cover {C : Set T} (hC : IsIrreducible C)
    (hS : ∀ i, IsClosed (S i)) (hcover : ⋃ i, S i = Set.univ) : ∃ i, C ⊆ S i := by
  obtain ⟨Z, hZ, h⟩ := isIrreducible_iff_sUnion_isClosed.1 hC (Set.finite_range S).toFinset
    (by simpa using hS) (by simp [hcover])
  obtain ⟨i, rfl⟩ := (Set.finite_range S).mem_toFinset.1 hZ
  exact ⟨i, h⟩

/-- If a space with finitely many irreducible components is covered by finitely many closed subsets
each of which contains a point outside the others, there are at least as many components as
subsets. -/
theorem card_le_ncard_irreducibleComponents_of_isClosed_cover
    (hT : (irreducibleComponents T).Finite) (hS : ∀ i, IsClosed (S i))
    (hcover : ⋃ i, S i = Set.univ) (hexcl : ∀ i, ∃ x ∈ S i, ∀ j, x ∈ S j → j = i) :
    Nat.card ι ≤ (irreducibleComponents T).ncard := by
  have := hT.to_subtype
  choose p hp huniq using hexcl
  refine Nat.card_le_card_of_injective (fun i ↦ (⟨irreducibleComponent (p i),
    irreducibleComponent_mem_irreducibleComponents _⟩ : irreducibleComponents T)) fun i j hij ↦ ?_
  obtain ⟨l, hl⟩ :=
    (isIrreducible_irreducibleComponent (x := p i)).exists_subset_of_isClosed_cover hS hcover
  have h : irreducibleComponent (p i) = irreducibleComponent (p j) := congrArg Subtype.val hij
  have hj : p j ∈ irreducibleComponent (p i) := h ▸ mem_irreducibleComponent
  exact (huniq i l (hl mem_irreducibleComponent)).symm.trans (huniq j l (hl hj))

/-- A space covered by finitely many irreducible closed subsets has at most as many irreducible
components as there are subsets. -/
theorem encard_irreducibleComponents_le_of_isClosed_cover (hS : ∀ i, IsClosed (S i))
    (hirr : ∀ i, IsIrreducible (S i)) (hcover : ⋃ i, S i = Set.univ) :
    (irreducibleComponents T).encard ≤ Nat.card ι := by
  have hsub : irreducibleComponents T ⊆ S '' Set.univ := fun C hC ↦ by
    obtain ⟨i, hi⟩ := hC.1.exists_subset_of_isClosed_cover hS hcover
    exact ⟨i, trivial, (hC.2 (hirr i) hi).antisymm hi⟩
  calc
    _ ≤ (S '' Set.univ).encard := Set.encard_mono hsub
    _ ≤ (Set.univ : Set ι).encard := Set.encard_image_le _ _
    _ = Nat.card ι := by rw [Set.encard_univ, ENat.card_eq_coe_natCard]

/-- In a connected space covered by finitely many nonempty closed subsets, any two of these are
joined by a chain of subsets in which consecutive ones meet. -/
theorem reflTransGen_inter_nonempty_of_isClosed_cover [ConnectedSpace T]
    (hS : ∀ i, IsClosed (S i)) (hcover : ⋃ i, S i = Set.univ) (hne : ∀ i, (S i).Nonempty)
    (i j : ι) : Relation.ReflTransGen (fun i j ↦ (S i ∩ S j).Nonempty) i j := by
  let A : Set ι := {k | Relation.ReflTransGen (fun i j ↦ (S i ∩ S j).Nonempty) i k}
  have hcompl : (⋃ k ∈ A, S k)ᶜ = ⋃ k ∈ Aᶜ, S k := by
    ext x
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hcover.ge (Set.mem_univ x))
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    exact ⟨fun h ↦ ⟨k, fun hkA ↦ h k hkA hk, hk⟩,
      fun ⟨l, hl, hxl⟩ m hm hxm ↦ hl (Relation.ReflTransGen.tail hm ⟨x, hxm, hxl⟩)⟩
  have hclosed (B : Set ι) : IsClosed (⋃ k ∈ B, S k) :=
    B.toFinite.isClosed_biUnion fun k _ ↦ hS k
  have huniv : ⋃ k ∈ A, S k = Set.univ := by
    refine IsClopen.eq_univ ⟨hclosed A, isClosed_compl_iff.1 (hcompl ▸ hclosed Aᶜ)⟩ ?_
    obtain ⟨x, hx⟩ := hne i
    exact ⟨x, Set.mem_biUnion (show i ∈ A from .refl) hx⟩
  obtain ⟨x, hx⟩ := hne j
  obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.1 (huniv.ge (Set.mem_univ x))
  exact Relation.ReflTransGen.tail hk ⟨x, hxk, hx⟩

end Components
