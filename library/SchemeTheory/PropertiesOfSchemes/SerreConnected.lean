/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.Tags.Attribute
public import SchemeTheory.PropertiesOfSchemes.Serre

import Preliminaries.MoreOnAlgebra.LocalCohomology.HartshorneConnectedness

/-!
# Connected schemes satisfying Serre's condition `(S₂)`

A connected Noetherian scheme satisfying `(S₂)` is irreducible as soon as one of its irreducible
components meets no other in a point of codimension at most one.

## Main results

* `AlgebraicGeometry.Scheme.isConnected_setOf_specializes_ne`: if the local ring at `z` has depth at
  least two, then the points `y ≠ z` specializing to `z` form a connected set.
* `AlgebraicGeometry.Scheme.eq_univ_of_mem_irreducibleComponents`: the criterion.

## References

* [Stacks Project, Tag 0BLR](https://stacks.math.columbia.edu/tag/0BLR)
-/

public section

universe u

open TopologicalSpace Set

/-- A nonempty closed subset of a sober space contains a point to which no other point of it
specializes: the generic point of one of its irreducible components. -/
theorem IsClosed.exists_mem_forall_specializes_eq {X : Type*} [TopologicalSpace X]
    [QuasiSober X] [T0Space X] {F : Set X} (hF : IsClosed F) (hne : F.Nonempty) :
    ∃ x ∈ F, ∀ y ∈ F, y ⤳ x → y = x := by
  obtain ⟨a, ha⟩ := hne
  have : QuasiSober F := hF.isClosedEmbedding_subtypeVal.quasiSober
  obtain ⟨x, hx⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := (⟨a, ha⟩ : F)))
    isClosed_irreducibleComponent
  refine ⟨x, x.2, fun y hy hyx ↦ ?_⟩
  have hle : irreducibleComponent (⟨a, ha⟩ : F) ⊆ closure {⟨y, hy⟩} :=
    hx.def ▸ closure_minimal (singleton_subset_iff.mpr
      (Topology.IsInducing.subtypeVal.specializes_iff.mp hyx).mem_closure) isClosed_closure
  have heq := eq_irreducibleComponent isIrreducible_singleton.closure.isPreirreducible hle
  exact congrArg Subtype.val ((show IsGenericPoint _ _ from heq).eq hx)

namespace AlgebraicGeometry.Scheme

variable {Z : Scheme.{u}}

/-- If the local ring of `Z` at `z` has depth at least two, then the points `y ≠ z` of `Z` that
specialize to `z` form a connected set: it is the image of the punctured spectrum of the local ring,
which is connected by [Stacks, Tag 0BLR]. -/
theorem isConnected_setOf_specializes_ne [IsLocallyNoetherian Z] (z : Z)
    (h : 2 ≤ Module.depth (Z.presheaf.stalk z) (IsLocalRing.maximalIdeal (Z.presheaf.stalk z))
      (Z.presheaf.stalk z)) :
    IsConnected {y : Z | y ⤳ z ∧ y ≠ z} := by
  have hU := DCAG.PuncturedSpectrum.isConnected_puncturedSpectrum_of_two_le_depth _ h
  have hinj := (Z.fromSpecStalk z).isEmbedding.injective
  suffices h : {y : Z | y ⤳ z ∧ y ≠ z} =
      Z.fromSpecStalk z '' {IsLocalRing.closedPoint (Z.presheaf.stalk z)}ᶜ from
    h ▸ hU.image _ (Z.fromSpecStalk z).continuous.continuousOn
  ext y
  constructor
  · rintro ⟨hy, hne⟩
    obtain ⟨q, rfl⟩ := range_fromSpecStalk.ge hy
    exact ⟨q, fun h ↦ hne ((congrArg _ h).trans fromSpecStalk_closedPoint), rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨range_fromSpecStalk.le ⟨q, rfl⟩,
      fun h ↦ hq (hinj (h.trans fromSpecStalk_closedPoint.symm))⟩

/-- If a point `z` lies on two irreducible components `A ≠ B`, then `A` has a point other than `z`
that specializes to `z`, namely its generic point. -/
private theorem nonempty_specializes_ne_inter {A B : Set Z} (hA : A ∈ irreducibleComponents Z)
    (hB : B ∈ irreducibleComponents Z) (hAB : A ≠ B) {z : Z} (hzA : z ∈ A) (hzB : z ∈ B) :
    ({y | y ⤳ z ∧ y ≠ z} ∩ A).Nonempty := by
  obtain ⟨a, ha⟩ := QuasiSober.sober hA.1 (isClosed_of_mem_irreducibleComponents A hA)
  refine ⟨a, ⟨ha.specializes hzA, ?_⟩, ha.mem⟩
  rintro rfl
  have hle : A ⊆ B := ha.def ▸ closure_minimal (singleton_subset_iff.mpr hzB)
    (isClosed_of_mem_irreducibleComponents B hB)
  exact hAB (hle.antisymm (hA.2 hB.1 hle))

/-- **Lemma 4.16** (`lem:connected`).

Source statement: "Let $S$ be an irreducible component of a connected Noetherian scheme $Z$ which
satisfies Serre's condition $(S_2)$. Assume that no point $z$ of $S$ such that $\mathcal{O}_{Z,z}$
has Krull dimension at most one lies on another irreducible component of $Z$. Then $Z = S$ as sets."
-/
@[paper Lan26n "lem:connected"]
theorem eq_univ_of_mem_irreducibleComponents [IsNoetherian Z] [ConnectedSpace Z]
    (hZ : HasPropertySk Z 2) {S : Set Z} (hS : S ∈ irreducibleComponents Z)
    (h : ∀ z ∈ S, ringKrullDim (Z.presheaf.stalk z) ≤ 1 →
      ∀ T ∈ irreducibleComponents Z, z ∈ T → T = S) :
    S = univ := by
  by_contra hne
  let W : Set Z := ⋃₀ (irreducibleComponents Z \ {S})
  have hSc : IsClosed S := isClosed_of_mem_irreducibleComponents S hS
  have hWc : IsClosed W := (NoetherianSpace.finite_irreducibleComponents.subset
    sdiff_subset).isClosed_sUnion fun T hT ↦ isClosed_of_mem_irreducibleComponents T hT.1
  have hSW (x : Z) (hx : x ∉ S) : x ∈ W :=
    ⟨_, ⟨irreducibleComponent_mem_irreducibleComponents x,
      fun h ↦ hx (h ▸ mem_irreducibleComponent)⟩,
      mem_irreducibleComponent⟩
  have hcov : univ ⊆ S ∪ W := fun x _ ↦ or_iff_not_imp_left.mpr (hSW x)
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem S).mp hne
  -- the generic point `z` of a component of `S ∩ W`
  obtain ⟨z, ⟨hzS, T, ⟨hT, hTS⟩, hzT⟩, hz⟩ := (hSc.inter hWc).exists_mem_forall_specializes_eq <| by
    simpa using isPreconnected_closed_iff.mp isPreconnected_univ S W hSc hWc hcov
      (by simpa using hS.1.nonempty) ⟨x, trivial, hSW x hx⟩
  have hdepth : 2 ≤ Module.depth (Z.presheaf.stalk z)
      (IsLocalRing.maximalIdeal (Z.presheaf.stalk z)) (Z.presheaf.stalk z) := by
    have hdim : (2 : WithBot ℕ∞) ≤ ringKrullDim (Z.presheaf.stalk z) :=
      (ENat.WithBot.add_one_le_iff (n := 1)).mpr (not_le.mp fun hd ↦ hTS (h z hzS hd T hT hzT))
    exact WithBot.coe_le_coe.mp ((le_min le_rfl hdim).trans (hZ z))
  obtain ⟨y, ⟨hyz, hne⟩, hy⟩ := isPreconnected_closed_iff.mp
    (isConnected_setOf_specializes_ne z hdepth).isPreconnected S W hSc hWc
    ((subset_univ _).trans hcov) (nonempty_specializes_ne_inter hS hT (Ne.symm hTS) hzS hzT)
    ((nonempty_specializes_ne_inter hT hS hTS hzT hzS).mono
      (inter_subset_inter_right _ (subset_sUnion_of_mem ⟨hT, hTS⟩)))
  exact hne (hz y hy hyz)

end AlgebraicGeometry.Scheme
