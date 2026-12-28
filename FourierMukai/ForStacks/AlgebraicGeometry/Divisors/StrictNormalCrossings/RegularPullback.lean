/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.StrictNormalCrossings.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Regular
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.StrictNormalCrossings.Component
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.RegularCodimensionOne
import FourierMukai.Tags.Attribute
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Regular.Flat
import StacksFrontier.AlgebraicGeometry.Curves.ComplementaryCurve.IntersectionNodes
import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleBasics.NormalCrossings.Components
import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleBasics.NormalCrossings.FlatPullback
import StacksFrontier.AlgebraicGeometry.Properties.Dimension
import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme
import StacksFrontier.AlgebraicGeometry.Properties.RegularCharacterization
import StacksFrontier.AlgebraicGeometry.Variety.FindingAffineOpens.OpenImmersionCriterion
import StacksFrontier.RingTheory.RegularLocalRing.Basic

/-!
# Strict normal crossings divisors and regular morphisms

The preimage of a strict normal crossings divisor under a regular morphism of locally Noetherian
schemes is a strict normal crossings divisor.  The preimage of each of its components is reduced and
is the disjoint union of the closures of the points of codimension one over the generic point of the
component.

A reduced divisor is given by its underlying closed subset; its ideal is Mathlib's
`AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal`, and the base change of a closed subscheme
is `AlgebraicGeometry.Scheme.IdealSheafData.comap`.

## Main results

* `AlgebraicGeometry.comap_vanishingIdeal_closure_and_pairwiseDisjoint`: the preimage of a
  component.
* `AlgebraicGeometry.eq_of_mem_preimage_closure`: no prime divisor occurs for two components.
* `AlgebraicGeometry.HasStrictNormalCrossingsSupport.preimage`: the preimage of the divisor.
* `AlgebraicGeometry.HasStrictNormalCrossingsSupport.preimage_of_smooth`: the preimage under a
  smooth morphism.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.27.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 01J3, 031E, 0BIA and 0CBP.
-/

public section

open CategoryTheory CategoryTheory.Limits Order TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} {p : X ⟶ Y}

/-- The preimage of the closure of a point `t` of codimension one under a flat morphism is the union
of the closures of the points of codimension one over `t`. -/
theorem preimage_closure_singleton_of_flat [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [Flat p]
    {t : Y} (ht : coheight t = 1) :
    p ⁻¹' closure {t} = ⋃ t' ∈ {t' : X | coheight t' = 1 ∧ p t' = t}, closure {t'} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_iUnion, ← specializes_iff_mem_closure, exists_prop]
  refine ⟨fun h ↦ ?_, fun ⟨t', ⟨_, h⟩, h'⟩ ↦ h ▸ h'.map p.continuous⟩
  obtain ⟨x₁, h₁, rfl⟩ := Flat.generalizingMap p h
  obtain ⟨z, hz, hz'⟩ := exists_genericPoint_specializes (p.asFiber x₁)
  refine ⟨_, ⟨coheight_eq_one_of_mem_genericPoints_fiber ht hz, ((p.fiberHomeo _) z).2⟩, ?_⟩
  have := hz'.map (p.fiberι _).continuous
  rw [p.fiberι_asFiber] at this
  exact this.trans h₁

/-- If the reduced subscheme on the closure of `t` is regular, then the closures of the points of
codimension one over `t` are pairwise disjoint, for they are the irreducible components of the
regular scheme $\overline{\{t\}} \times_Y X$. -/
theorem pairwiseDisjoint_closure_singleton_of_isRegular [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] (hp : p.IsRegular) {t : Y} (ht : coheight t = 1)
    (h : IsRegular (vanishingIdeal ⟨closure {t}, isClosed_closure⟩).subscheme) :
    {t' : X | coheight t' = 1 ∧ p t' = t}.PairwiseDisjoint fun t' ↦ closure {t'} := by
  have := hp.flat
  set i := (vanishingIdeal ⟨closure {t}, isClosed_closure⟩).subschemeι
  have hi : Set.range i = closure {t} := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  let j := pullback.fst p i
  have hj : Set.range j = p ⁻¹' closure {t} := by rw [Scheme.Pullback.range_fst, hi]
  have hX' : IsRegular (pullback p i) :=
    (hp.of_isPullback (IsPullback.of_hasPullback p i)).isRegular_source h
  refine fun t₁ h₁ t₂ h₂ hne ↦ Set.disjoint_left.2 fun x hx₁ hx₂ ↦ hne ?_
  obtain ⟨s₁, rfl⟩ := hj.ge (show p t₁ ∈ closure {t} from h₁.2 ▸ subset_closure rfl)
  obtain ⟨s₂, rfl⟩ := hj.ge (show p t₂ ∈ closure {t} from h₂.2 ▸ subset_closure rfl)
  rw [← specializes_iff_mem_closure] at hx₁ hx₂
  obtain ⟨w, rfl⟩ := hx₁.mem_closed j.isClosedEmbedding.isClosed_range ⟨s₁, rfl⟩
  rw [j.isClosedEmbedding.isInducing.specializes_iff, specializes_iff_mem_closure] at hx₁ hx₂
  have hX'' := ((isRegular_tfae (pullback p i)).out 1 2 rfl rfl).1 hX'
  have := hX''.1
  have := hX''.2 w
  have hj₁ (z) : 1 ≤ coheight (j z) := (ht.ge.trans (coheight_anti (Scheme.le_iff_specializes.2
    (specializes_iff_mem_closure.2 (hj.le ⟨z, rfl⟩))))).trans (coheight_apply_le_of_flat _)
  have hs := Stacks.Curves.irreducibleComponents_eq_of_stalkDomain (IsRegularLocalRing.isDomain _)
    (mem_genericPoints_of_isClosedImmersion j hj₁ h₁.1)
    (mem_genericPoints_of_isClosedImmersion j hj₁ h₂.1) hx₁ hx₂
  rw [((specializes_iff_closure_subset.2 hs.ge).antisymm
    (specializes_iff_closure_subset.2 hs.le)).eq]

/-- If the base change of a reduced closed subscheme is reduced, then it is the reduced subscheme on
the preimage. -/
theorem comap_vanishingIdeal_of_isReduced_subscheme (f : X ⟶ Y) (Z : Closeds Y)
    [IsReduced ((vanishingIdeal Z).comap f).subscheme] :
    (vanishingIdeal Z).comap f = vanishingIdeal (Z.preimage f.continuous) := by
  refine Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme _ _ ?_
  ext1
  simp

/-- The base change of a regular closed subscheme along a regular morphism is the reduced subscheme
on the preimage. -/
theorem comap_vanishingIdeal_of_isRegular_subscheme [IsLocallyNoetherian X]
    (hp : p.IsRegular) (Z : Closeds Y) (h : IsRegular (vanishingIdeal Z).subscheme) :
    (vanishingIdeal Z).comap p = vanishingIdeal (Z.preimage p.continuous) := by
  have hX' : IsRegular (pullback p (vanishingIdeal Z).subschemeι) :=
    (hp.of_isPullback (IsPullback.of_hasPullback p _)).isRegular_source h
  have := isNormal_of_isRegular _ hX'
  have : IsReduced ((vanishingIdeal Z).comap p).subscheme :=
    isReduced_of_isOpenImmersion ((vanishingIdeal Z).comapIso p).hom
  exact comap_vanishingIdeal_of_isReduced_subscheme p Z

/-- **Lemma 9.27** (`lem:vanishing-snc-base-change`), the preimages of the components.

Source statement: "Let $p\colon Y^\prime \to Y$ be a regular morphism of Noetherian schemes with $Y$
regular.  Consider a strict normal crossings divisor $D = \sum_i D_i$ on $Y$ with components $D_i$
[...].  Then every $D_i \times_Y Y^\prime$ is a disjoint union of prime divisors of $Y^\prime$."

The divisor `D` is the reduced subscheme on the closed subset `Z`, and its components are the
closures of the points `t` of the set `T`.  For `t ∈ T` the subscheme $D_t \times_Y Y^\prime$ is the
reduced subscheme on the preimage of the closure of `t`, and this preimage is the disjoint union of
the closures of the points of codimension one over `t`.  The schemes are locally Noetherian, `T`
need not be finite, and the regularity of `Y`, which holds at the points of `D` by the definition of
strict normal crossings, is not assumed. -/
@[paper Lan26m "lem:vanishing-snc-base-change" "(components)"]
theorem comap_vanishingIdeal_closure_and_pairwiseDisjoint [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] (hp : p.IsRegular) {T : Set Y} (hT : ∀ t ∈ T, coheight t = 1)
    {Z : Closeds Y} (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t})
    (h : HasStrictNormalCrossingsSupport Z) {t : Y} (ht : t ∈ T) :
    (vanishingIdeal ⟨closure {t}, isClosed_closure⟩).comap p =
        vanishingIdeal ⟨p ⁻¹' closure {t}, isClosed_closure.preimage p.continuous⟩ ∧
      p ⁻¹' closure {t} = ⋃ t' ∈ {t' : X | coheight t' = 1 ∧ p t' = t}, closure {t'} ∧
      {t' : X | coheight t' = 1 ∧ p t' = t}.PairwiseDisjoint fun t' ↦ closure {t'} := by
  have hreg := isRegular_subscheme_vanishingIdeal_closure hT hZ h ht
  have := hp.flat
  exact ⟨comap_vanishingIdeal_of_isRegular_subscheme hp _ hreg,
    preimage_closure_singleton_of_flat (hT t ht),
    pairwiseDisjoint_closure_singleton_of_isRegular hp (hT t ht) hreg⟩

/-- One is not a dimension increased by two. -/
private theorem add_two_ne_one (d : WithBot ℕ∞) : d + (2 : ℕ) ≠ (1 : ℕ∞) := by
  cases d with
  | bot => simp
  | coe d =>
    intro hd
    have hd' : d + (2 : ℕ) = 1 := WithBot.coe_injective hd
    exact absurd (hd' ▸ le_add_self : (2 : ℕ∞) ≤ 1) (by decide)

/-- **Lemma 9.27** (`lem:vanishing-snc-base-change`), the indices.

Source statement: "[...] and no prime divisor occurs for two indices."

A point of codimension one of $Y^\prime$ cannot lie over two components: their local equations form
a regular sequence with two elements in its local ring, whose dimension is one. -/
@[paper Lan26m "lem:vanishing-snc-base-change" "(indices)"]
theorem eq_of_mem_preimage_closure [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (hp : p.IsRegular) {T : Set Y} (hT : ∀ t ∈ T, coheight t = 1) {Z : Closeds Y}
    (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t})
    (h : HasStrictNormalCrossingsSupport Z) {t₁ t₂ : Y} (h₁ : t₁ ∈ T) (h₂ : t₂ ∈ T)
    {t' : X} (ht' : coheight t' = 1)
    (h₁' : p t' ∈ closure {t₁}) (h₂' : p t' ∈ closure {t₂}) : t₁ = t₂ := by
  by_contra hne
  have := hp.flat
  obtain ⟨zs, hl, hm, hw, -⟩ := exists_isWeaklyRegular_ofList_eq_stalk_vanishingIdeal_closure_sup
    hT hZ h h₁ h₂ hne (specializes_iff_mem_closure.2 h₁') (specializes_iff_mem_closure.2 h₂')
  let : Algebra (Y.presheaf.stalk (p t')) (X.presheaf.stalk t') := (p.stalkMap t').hom.toAlgebra
  have : Module.Flat (Y.presheaf.stalk (p t')) (X.presheaf.stalk t') := Flat.stalkMap p t'
  have hr := (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal
    (M := X.presheaf.stalk t') (List.forall_mem_map.2 fun z hz ↦
      ((IsLocalRing.local_hom_TFAE (p.stalkMap t').hom).out 1 3 rfl rfl).1 inferInstance
        (Ideal.mem_map_of_mem _ (hm z hz)))).2 hw.of_flat
  have hd := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular _ hr
  rw [List.length_map, hl, ringKrullDim_stalk_eq_coheight, ht'] at hd
  exact add_two_ne_one _ hd

/-- **Lemma 9.27** (`lem:vanishing-snc-base-change`), the sum.

Source statement: "The sum $D \times_Y Y^\prime$ of all these prime divisors is a strict normal
crossings divisor."

The sum is the reduced subscheme on the preimage of the support `Z` of `D`.  That local equations
pull back to part of a regular system of parameters is AxiomMath's
`Stacks.Divisors.isStrictNormalCrossingsDivisor_comap_of_flat`. -/
@[paper Lan26m "lem:vanishing-snc-base-change" "(strict normal crossings)"]
theorem HasStrictNormalCrossingsSupport.preimage [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (hp : p.IsRegular) {Z : Closeds Y} (h : HasStrictNormalCrossingsSupport Z) :
    HasStrictNormalCrossingsSupport (Z.preimage p.continuous) := by
  have := hp.flat
  have h' := Stacks.Divisors.isStrictNormalCrossingsDivisor_comap_of_flat p
    hp.isRegularLocalRing_stalk_quotient _ h
  have := ((Stacks.Divisors.isStrictNormalCrossingsDivisor_iff _ h'.1).1 h').1
  rw [comap_vanishingIdeal_of_isReduced_subscheme p Z] at h'
  exact h'

/-- The preimage of a closed subset with strict normal crossings support under a smooth morphism,
for example under an open immersion, has strict normal crossings support.  By AxiomMath's
`Stacks.Divisors.isStrictNormalCrossingsDivisor_comap` ([Stacks, Tag 0CBP]). -/
theorem HasStrictNormalCrossingsSupport.preimage_of_smooth [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] (p : X ⟶ Y) [Smooth p] {Z : Closeds Y}
    (h : HasStrictNormalCrossingsSupport Z) :
    HasStrictNormalCrossingsSupport (Z.preimage p.continuous) := by
  have h' := Stacks.Divisors.isStrictNormalCrossingsDivisor_comap p _ h
  have := ((Stacks.Divisors.isStrictNormalCrossingsDivisor_iff _ h'.1).1 h').1
  rw [comap_vanishingIdeal_of_isReduced_subscheme p Z] at h'
  exact h'

end AlgebraicGeometry
