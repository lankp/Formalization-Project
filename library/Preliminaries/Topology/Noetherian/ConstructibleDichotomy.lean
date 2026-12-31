/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Noetherian/ConstructibleDichotomy.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; the proofs;
constructible sets are those of Mathlib.
-/
module

public import Mathlib.Topology.Sober
public import Preliminaries.Topology.Constructible.IrreducibleMeet
public import Preliminaries.Topology.Noetherian.Retrocompact
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Constructible subsets of a Noetherian space

A subset `E` of a Noetherian space is constructible exactly when, for every irreducible closed
subset `Z`, the intersection `E ∩ Z` contains a nonempty open subset of `Z` or is not dense in `Z`.

## Main definitions

* `ContainsNonemptyOpenOf`, `IsDenseIn`: the two alternatives.

## Main results

* `isConstructible_iff_containsNonemptyOpenOf_or_not_isDenseIn`: the characterization.
* `isConstructible_of_constant_near_genericPoints`: the fibres of a function that is constant near
  the generic point of each irreducible closed subset are constructible.

## References

* [Stacks Project, Tag 053Z](https://stacks.math.columbia.edu/tag/053Z)
-/

@[expose] public section

open Topology TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- The intersection `E ∩ Z` contains a nonempty open subset of `Z`. -/
def ContainsNonemptyOpenOf (E Z : Set X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ (U ∩ Z).Nonempty ∧ U ∩ Z ⊆ E ∩ Z

/-- The intersection `E ∩ Z` is dense in `Z`. -/
def IsDenseIn (E Z : Set X) : Prop :=
  Z ⊆ closure (E ∩ Z)

/-- A locally closed subset of a Noetherian space is constructible. -/
@[ega "0 9.1.5" "special case",
  ega "0 9.1.7" "sufficiency",
  ega "0 9.2.1" "partial",
  ega "IV 1.8.1" "special case",
  ega "IV 1.9.5" "(v), special case",
  ega "IV 10.1.1" "special case"]
lemma IsLocallyClosed.isConstructible [NoetherianSpace X] {L : Set X} (hL : IsLocallyClosed L) :
    IsConstructible L := by
  obtain ⟨U, F, hU, hF, rfl⟩ := hL
  exact ((noetherianSpace_isRetrocompact X U).isConstructible hU).inter <|
    isConstructible_compl.mp <| (noetherianSpace_isRetrocompact X _).isConstructible hF.isOpen_compl

/-- For a constructible `E` and an irreducible `Z`, the intersection `E ∩ Z` contains a nonempty
open subset of `Z` or is not dense in `Z`. -/
@[ega "0 9.2.2" "necessity", sga "1 IV 6.1" "necessity"]
lemma containsNonemptyOpenOf_or_not_isDenseIn {E : Set X} (hE : IsConstructible E) {Z : Set X}
    (hZ : IsIrreducible Z) : ContainsNonemptyOpenOf E Z ∨ ¬ IsDenseIn E Z := by
  obtain ⟨U, hU, ⟨x, hxU, hxZ⟩, h | h⟩ := hE.exists_isOpen_inter_subset_or_disjoint hZ
  · exact .inl ⟨U, hU, ⟨x, hxU, hxZ⟩, Set.subset_inter h Set.inter_subset_right⟩
  · refine .inr fun hd ↦ ?_
    obtain ⟨y, hyU, hyE, hyZ⟩ := mem_closure_iff.mp (hd hxZ) U hU hxU
    exact Set.disjoint_left.mp h ⟨hyU, hyZ⟩ hyE

/-- A nonempty closed set that is not irreducible is the union of two proper closed subsets. -/
private lemma exists_isClosed_ssubset_union_eq {F : Set X} (hF : IsClosed F) (hne : F.Nonempty)
    (hni : ¬ IsIrreducible F) :
    ∃ F₁ F₂ : Set X, IsClosed F₁ ∧ IsClosed F₂ ∧ F₁ ⊂ F ∧ F₂ ⊂ F ∧ F₁ ∪ F₂ = F := by
  have h : ¬ IsPreirreducible F := fun hp ↦ hni ⟨hne, hp⟩
  rw [isPreirreducible_iff_isClosed_union_isClosed] at h
  push Not at h
  obtain ⟨C₁, C₂, hC₁, hC₂, hsub, h₁, h₂⟩ := h
  refine ⟨F ∩ C₁, F ∩ C₂, hF.inter hC₁, hF.inter hC₂,
    ⟨Set.inter_subset_left, fun h ↦ h₁ fun x hx ↦ (h hx).2⟩,
    ⟨Set.inter_subset_left, fun h ↦ h₂ fun x hx ↦ (h hx).2⟩, ?_⟩
  rw [← Set.inter_union_distrib_left, Set.inter_eq_left]
  exact hsub

/-- Let `F` be closed in a Noetherian space such that `E ∩ F'` is constructible for every closed
`F' ⊂ F`. If `E ∩ F` contains a nonempty open subset of `F` or is not dense in `F`, it is
constructible. -/
private lemma isConstructible_inter_of_forall_ssubset [NoetherianSpace X] {E F : Set X}
    (hF : IsClosed F) (IH : ∀ F' : Set X, IsClosed F' → F' ⊂ F → IsConstructible (E ∩ F'))
    (h : ContainsNonemptyOpenOf E F ∨ ¬ IsDenseIn E F) : IsConstructible (E ∩ F) := by
  obtain ⟨U, hU, ⟨x, hxU, hxF⟩, hc⟩ :
      ∃ U, IsOpen U ∧ (U ∩ F).Nonempty ∧ IsConstructible (E ∩ F ∩ U) := by
    obtain ⟨U, hU, hne, hUE⟩ | h := h
    · refine ⟨U, hU, hne, ?_⟩
      rw [show E ∩ F ∩ U = U ∩ F from Set.Subset.antisymm (fun _ hy ↦ ⟨hy.2, hy.1.2⟩)
        fun _ hy ↦ ⟨hUE hy, hy.1⟩]
      exact (hU.isLocallyClosed.inter hF.isLocallyClosed).isConstructible
    · obtain ⟨x, hxF, hx⟩ := Set.not_subset.mp h
      refine ⟨_, isClosed_closure.isOpen_compl, ⟨x, hx, hxF⟩, ?_⟩
      rw [← Set.sdiff_eq, Set.sdiff_eq_empty.mpr subset_closure]
      exact .empty
  have hlt : F \ U ⊂ F := ⟨Set.sdiff_subset, fun h ↦ (h hxF).2 hxU⟩
  convert hc.union (IH _ (hF.sdiff hU) hlt) using 1
  rw [← Set.inter_sdiff_assoc, Set.inter_union_sdiff]

/-- Let `E` be a subset of a Noetherian space such that for every irreducible closed `Z` the
intersection `E ∩ Z` contains a nonempty open subset of `Z` or is not dense in `Z`. Then `E ∩ F` is
constructible for every closed `F`. -/
@[ega "0 9.2.3" "partial", ega "0 9.3.2" "special case", sga "1 IV 6.1" "sufficiency"]
lemma isConstructible_inter_of_forall_isIrreducible [NoetherianSpace X] {E : Set X}
    (h : ∀ Z : Set X, IsIrreducible Z → IsClosed Z → ContainsNonemptyOpenOf E Z ∨ ¬ IsDenseIn E Z)
    (F : Closeds X) : IsConstructible (E ∩ F) := by
  induction F using WellFoundedLT.induction with
  | _ F ih =>
    have IH (G : Set X) (hG : IsClosed G) (hlt : G ⊂ F) : IsConstructible (E ∩ G) :=
      ih ⟨G, hG⟩ hlt
    obtain hF | hF := (F : Set X).eq_empty_or_nonempty
    · rw [hF, Set.inter_empty]
      exact .empty
    by_cases hirr : IsIrreducible (F : Set X)
    · exact isConstructible_inter_of_forall_ssubset F.isClosed IH (h F hirr F.isClosed)
    · obtain ⟨F₁, F₂, h₁, h₂, hlt₁, hlt₂, hF⟩ := exists_isClosed_ssubset_union_eq F.isClosed hF hirr
      rw [← hF, Set.inter_union_distrib_left]
      exact (IH F₁ h₁ hlt₁).union (IH F₂ h₂ hlt₂)

/-- A subset `E` of a Noetherian space is constructible if and only if for every irreducible closed
`Z` the intersection `E ∩ Z` contains a nonempty open subset of `Z` or is not dense in `Z`. -/
@[stacks 053Z,
  ega "0 9.2.3",
  sga "1 IV 6.1",
  ega "0 9.2.2" "necessity",
  ega "0 9.3.2" "special case",
  ega "IV 9.2.5" "more general"]
theorem isConstructible_iff_containsNonemptyOpenOf_or_not_isDenseIn [NoetherianSpace X]
    (E : Set X) :
    IsConstructible E ↔
      ∀ Z : Set X, IsIrreducible Z → IsClosed Z →
        ContainsNonemptyOpenOf E Z ∨ ¬ IsDenseIn E Z := by
  refine ⟨fun hE Z hZ _ ↦ containsNonemptyOpenOf_or_not_isDenseIn hE hZ, fun h ↦ ?_⟩
  simpa using isConstructible_inter_of_forall_isIrreducible h ⊤

/-- Let `g` be a function on a Noetherian quasi-sober space that is constant on a nonempty open
subset of the closure of each point. Then the fibres of `g` are constructible. -/
@[ega "0 9.2.3" "partial", ega "0 9.3.2" "sufficiency direction", sga "1 IV 6.1" "special case"]
lemma isConstructible_of_constant_near_genericPoints {T : Type*} [TopologicalSpace T]
    [NoetherianSpace T] [QuasiSober T] {A : Type*} (g : T → A)
    (h : ∀ y : T, ∃ V : Opens (closure ({y} : Set T)), Nonempty V ∧ ∃ a, ∀ z : V, g z.1.1 = a)
    (a : A) : IsConstructible {y | g y = a} := by
  refine (isConstructible_iff_containsNonemptyOpenOf_or_not_isDenseIn _).2 fun Z hZ hcZ ↦ ?_
  obtain ⟨V, hV, b, hb⟩ := h hZ.genericPoint
  have e := hZ.closure_genericPoint hcZ
  obtain ⟨U, hU, he⟩ := isOpen_induced_iff.mp V.isOpen
  obtain ⟨z⟩ := hV
  have hzZ : z.1.1 ∈ Z := by simpa only [e] using z.1.2
  have hzU : z.1.1 ∈ U := (Set.ext_iff.mp he z.1).mpr z.2
  have hUb : ∀ x ∈ U ∩ Z, g x = b := fun x hx ↦
    hb ⟨⟨x, by simpa only [e] using hx.2⟩, (Set.ext_iff.mp he _).mp hx.1⟩
  by_cases hab : b = a
  · exact Or.inl ⟨U, hU, ⟨_, hzU, hzZ⟩, fun x hx ↦ ⟨(hUb x hx).trans hab, hx.2⟩⟩
  · refine Or.inr fun hd ↦ ?_
    obtain ⟨x, hxU, hx⟩ := mem_closure_iff.mp (hd hzZ) U hU hzU
    exact hab ((hUb x ⟨hxU, hx.2⟩).symm.trans hx.1)
