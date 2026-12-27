/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Regular
public import Mathlib.AlgebraicGeometry.Fiber
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Basic
import FourierMukai.Tags.Attribute
import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.LocalRing
import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.FibreStalk
import StacksFrontier.AlgebraicGeometry.Properties.Dimension
import StacksFrontier.AlgebraicGeometry.Properties.NormalStalkDvr
import StacksFrontier.RingTheory.RegularLocalRing.Basic

/-!
# Points of codimension one under flat and regular morphisms

Let $p \colon X \to Y$ be a flat morphism of locally Noetherian schemes.  The codimension of a point
of `X` is the sum of the codimension of its image and of its codimension in the fibre.  Hence, a
point of codimension one is mapped to a point of codimension one, and then it is a generic point of
the fibre, or to a generic point of `Y`.  If `p` is regular, uniformizers pull back to uniformizers
in the first case; in the second case nonzero elements of the local ring pull back to units.

The codimension of a point is `Order.coheight` for the specialization order.

## Main results

* `AlgebraicGeometry.coheight_fiberι_of_flat`: codimensions add up.
* `AlgebraicGeometry.Scheme.Hom.IsRegular.coheight_eq_one_or_eq_zero`: the two cases.
* `AlgebraicGeometry.Scheme.Hom.IsRegular.irreducible_stalkMap`: uniformizers.
* `AlgebraicGeometry.Scheme.Hom.isUnit_stalkMap_of_coheight_eq_zero`: units.
* `AlgebraicGeometry.finite_setOf_coheight_eq_one_and_mem`: a closed subset without generic points
  has only finitely many points of codimension one.
* `AlgebraicGeometry.finite_setOf_coheight_eq_one_and_apply_mem`: only finitely many points of
  codimension one lie over a finite set of points of codimension one.
* `AlgebraicGeometry.exists_mem_nhds_finite_inter_setOf_coheight_eq_one`: the same for locally
  finite sets and locally Noetherian schemes.
* `AlgebraicGeometry.exists_coheight_eq_one_and_apply_eq`: existence of such points.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Remark 9.29.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 00HS, 00ON and 0GMC.
-/

public section

open CategoryTheory IsLocalRing Order
open scoped Topology

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} {p : X ⟶ Y}

/-- **Codimensions add up along a flat morphism**: the codimension of a point `z` of the fibre over
`y` in the source is the sum of the codimension of `y` and of the codimension of `z` in the fibre.
-/
theorem coheight_fiberι_of_flat [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [Flat p] {y : Y}
    (z : p.fiber y) : coheight (p.fiberι y z) = coheight y + coheight z := by
  obtain ⟨⟨x, rfl⟩, rfl⟩ := (p.fiberHomeo y).symm.surjective z
  have h := ringKrullDim_stalk_eq_add_ringKrullDim_stalk_fiber_of_flat p x
  simp only [ringKrullDim_stalk_eq_coheight] at h
  rw [p.fiberι_fiberHomeo_symm]
  exact_mod_cast h

/-- A flat morphism does not increase the codimension of a point. -/
theorem coheight_apply_le_of_flat [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [Flat p] (x : X) :
    coheight (p x) ≤ coheight x := by
  conv_rhs => rw [← p.fiberι_asFiber x, coheight_fiberι_of_flat]
  exact le_self_add

/-- The generic points of the irreducible components are the points of codimension zero. -/
theorem mem_genericPoints_iff_coheight_eq_zero {x : X} : x ∈ genericPoints X ↔ coheight x = 0 := by
  rw [mem_genericPoints_iff_isMax, coheight_eq_zero]

/-- **Remark 9.29** (`rem:vanishing-regular-pullback`), the converse.

Source statement: "Conversely, let $P$ be a prime divisor of $W$ with generic point $\xi$ such that
the fiber of $p$ over $\xi$ is nonempty.  Pick a generic point $\xi^\prime$ of an irreducible
component of this fiber.  [...]  Hence, the closure of $\xi^\prime$ is a prime divisor of
$W^\prime$, and the first case occurs for it."

Flatness is enough. -/
@[paper Lan26m "rem:vanishing-regular-pullback" "(converse)"]
theorem coheight_eq_one_of_mem_genericPoints_fiber [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [Flat p] {y : Y} (hy : coheight y = 1) {z : p.fiber y} (hz : z ∈ genericPoints (p.fiber y)) :
    coheight (p.fiberι y z) = 1 := by
  rw [coheight_fiberι_of_flat, hy, mem_genericPoints_iff_coheight_eq_zero.1 hz, add_zero]

/-- Over every point of codimension one in the image of a flat morphism lies a point of codimension
one. -/
theorem exists_coheight_eq_one_and_apply_eq [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [Flat p] {y : Y} (hy : coheight y = 1) (h : y ∈ Set.range p) :
    ∃ x : X, coheight x = 1 ∧ p x = y := by
  obtain ⟨x, rfl⟩ := h
  have : Nonempty (p.fiber (p x)) := ⟨p.asFiber x⟩
  obtain ⟨z, hz⟩ : (genericPoints (p.fiber (p x))).Nonempty := by
    rw [← closure_nonempty_iff, genericPoints.closure]
    exact Set.univ_nonempty
  exact ⟨_, coheight_eq_one_of_mem_genericPoints_fiber hy hz, ((p.fiberHomeo _) z).2⟩

/-- A point of codimension at least one which specializes to a point of codimension at most one is
equal to it. -/
theorem eq_of_specializes_of_coheight_le_one {a b : Y} (h : a ⤳ b) (ha : 1 ≤ coheight a)
    (hb : coheight b ≤ 1) : a = b := by
  by_contra hne
  have hlt : b < a := lt_of_le_not_ge (Scheme.le_iff_specializes.2 h) fun h' ↦
    hne (h.antisymm (Scheme.le_iff_specializes.1 h')).eq
  exact absurd ((add_le_add_left ha 1).trans ((coheight_add_one_le hlt).trans hb)) (by decide)

/-- A point of codimension one on a closed subscheme which contains no generic point of the ambient
scheme is a generic point of the subscheme. -/
theorem mem_genericPoints_of_isClosedImmersion {Z : Scheme.{u}} (j : Z ⟶ X) [IsClosedImmersion j]
    (hj : ∀ z, 1 ≤ coheight (j z)) {s : Z} (hs : coheight (j s) = 1) : s ∈ genericPoints Z :=
  (mem_genericPoints_iff_isMax _ s).2 fun b hb ↦ (j.isClosedEmbedding.injective
    (eq_of_specializes_of_coheight_le_one
      ((Scheme.le_iff_specializes.1 hb).map j.continuous) (hj b) hs.le)).le

/-- **Finiteness**: a closed subset of a Noetherian scheme which contains no generic point of the
scheme contains only finitely many points of codimension one, for these are generic points of its
irreducible components. -/
theorem finite_setOf_coheight_eq_one_and_mem [IsNoetherian X] (K : TopologicalSpace.Closeds X)
    (hK : ∀ x ∈ K, 1 ≤ coheight x) : {x : X | coheight x = 1 ∧ x ∈ K}.Finite := by
  let j := (Scheme.IdealSheafData.vanishingIdeal K).subschemeι
  have hj : Set.range j = K := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have : TopologicalSpace.NoetherianSpace (Scheme.IdealSheafData.vanishingIdeal K).subscheme :=
    j.isClosedEmbedding.isInducing.noetherianSpace
  refine ((genericPoints.finite
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents).image j).subset ?_
  rintro x ⟨hx, hxK⟩
  obtain ⟨z, rfl⟩ := hj.ge hxK
  exact ⟨z, mem_genericPoints_of_isClosedImmersion j (fun z ↦ hK _ (hj.le ⟨z, rfl⟩)) hx, rfl⟩

/-- For a flat morphism from a Noetherian scheme, only finitely many points of codimension one lie
over a given finite set `T` of points of codimension one, since the preimage of the closure of `T`
contains no generic point. -/
theorem finite_setOf_coheight_eq_one_and_apply_mem [IsNoetherian X] [IsLocallyNoetherian Y] [Flat p]
    {T : Set Y} (hT : T.Finite) (hT' : ∀ t ∈ T, coheight t = 1) :
    {x : X | coheight x = 1 ∧ p x ∈ T}.Finite := by
  let K : TopologicalSpace.Closeds X :=
    ⟨p ⁻¹' ⋃ t ∈ T, closure {t}, (hT.isClosed_biUnion fun _ _ ↦ isClosed_closure).preimage
      p.continuous⟩
  refine (finite_setOf_coheight_eq_one_and_mem K fun x hx ↦ ?_).subset fun x hx ↦
    ⟨hx.1, Set.mem_biUnion hx.2 (subset_closure rfl)⟩
  obtain ⟨t, ht, h⟩ := Set.mem_iUnion₂.1 hx
  exact (hT' t ht).ge.trans ((coheight_anti (Scheme.le_iff_specializes.2
    (specializes_iff_mem_closure.2 h))).trans (coheight_apply_le_of_flat x))

/-- For a flat morphism, a locally finite set of points of codimension one has a locally finite set
of points of codimension one over it. -/
theorem exists_mem_nhds_finite_inter_setOf_coheight_eq_one [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] [Flat p] {T : Set Y} (hT : ∀ t ∈ T, coheight t = 1) {x : X}
    (h : ∃ W ∈ 𝓝 (p x), (W ∩ T).Finite) :
    ∃ V ∈ 𝓝 x, (V ∩ {x' | coheight x' = 1 ∧ p x' ∈ T}).Finite := by
  obtain ⟨W, hW, hfin⟩ := h
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUW⟩ := X.isBasis_affineOpens.mem_nhds_iff.1
    (p.continuous.continuousAt hW)
  let ι := Scheme.Opens.ι U
  have : IsAffine U := hU
  have : IsNoetherian U := {}
  refine ⟨U, U.isOpen.mem_nhds hxU, ((finite_setOf_coheight_eq_one_and_apply_mem (p := ι ≫ p)
    hfin fun t ht ↦ hT t ht.2).image ι).subset ?_⟩
  rintro x' ⟨hx', h₁, h₂⟩
  exact ⟨⟨x', hx'⟩, ⟨(Scheme.coheight_apply_of_isIso_stalkMap ι _).symm.trans h₁, hUW hx', h₂⟩, rfl⟩

/-- **Remark 9.29** (`rem:vanishing-regular-pullback`), the second case.

Source statement: "The point $\xi$ is a generic point of $W$.  Then every nonzero element of the
field $\mathcal{O}_{W,\xi}$ pulls back to a unit of $\mathcal{O}_{W^\prime,\xi^\prime}$."

It holds for every morphism to a reduced scheme. -/
@[paper Lan26m "rem:vanishing-regular-pullback" "(second case)"]
theorem Scheme.Hom.isUnit_stalkMap_of_coheight_eq_zero [IsReduced Y] (x : X)
    (h : coheight (p x) = 0) {a : Y.presheaf.stalk (p x)} (ha : a ≠ 0) :
    IsUnit ((p.stalkMap x).hom a) := by
  have : Ring.KrullDimLE 0 (Y.presheaf.stalk (p x)) := by
    rw [ringKrullDimZero_iff_ringKrullDim_eq_zero, ringKrullDim_stalk_eq_coheight, h]; rfl
  refine IsUnit.map _ (by_contra fun hu ↦ ha ?_)
  exact (Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.2 ((mem_maximalIdeal a).2 hu)).eq_zero

namespace Scheme.Hom.IsRegular

/-- **Remark 9.29** (`rem:vanishing-regular-pullback`), the two cases.

Source statement: "Let $p\colon W^\prime \to W$ be a regular morphism of normal Noetherian schemes.
Consider a prime divisor $P^\prime$ of $W^\prime$ with generic point $\xi^\prime$.  Set
$\xi := p(\xi^\prime)$.  By \eqref{eq:vanishing-dimension-formula}, one of the following two cases
occurs: The point $\xi$ is the generic point of a prime divisor $P$, and
$\mathcal{O}_{W^\prime,\xi^\prime}/\mathfrak{m}_\xi\mathcal{O}_{W^\prime,\xi^\prime}$ is a field.
[...]  The point $\xi$ is a generic point of $W$."

That the quotient is a field is stated as the equality of $\mathfrak{m}_\xi
\mathcal{O}_{W^\prime,\xi^\prime}$ with the maximal ideal.  Normality is not needed. -/
@[paper Lan26m "rem:vanishing-regular-pullback" "(two cases)"]
theorem coheight_eq_one_or_eq_zero [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] (hp : p.IsRegular) {x : X} (h : coheight x = 1) :
    (coheight (p x) = 1 ∧ (maximalIdeal (Y.presheaf.stalk (p x))).map (p.stalkMap x).hom =
      maximalIdeal (X.presheaf.stalk x)) ∨ coheight (p x) = 0 := by
  have := hp.flat
  have h' := coheight_fiberι_of_flat (p.asFiber x)
  rw [p.fiberι_asFiber, h] at h'
  have hle : coheight (p x) ≤ 1 := h ▸ coheight_apply_le_of_flat x
  refine (Order.le_one_iff.1 hle).symm.imp_left fun h₁ ↦ ⟨h₁, ?_⟩
  have := hp.isRegularLocalRing_stalk_quotient x
  have := IsRegularLocalRing.isDomain (X.presheaf.stalk x ⧸
    (maximalIdeal (Y.presheaf.stalk (p x))).map (p.stalkMap x).hom)
  have : Ring.KrullDimLE 0 (X.presheaf.stalk x ⧸
      (maximalIdeal (Y.presheaf.stalk (p x))).map (p.stalkMap x).hom) := by
    rw [ringKrullDimZero_iff_ringKrullDim_eq_zero,
      ringKrullDim_eq_of_ringEquiv (quotientStalkEquivFiberStalk p x),
      ringKrullDim_stalk_eq_coheight, show coheight (p.asFiber x) = 0 by simpa [h₁] using h'.symm]
    simp
  exact eq_maximalIdeal (Ideal.Quotient.maximal_of_isField _ Ring.KrullDimLE.isField_of_isDomain)

/-- **Remark 9.29** (`rem:vanishing-regular-pullback`), the first case.

Source statement: "Then a uniformizer of $\mathcal{O}_{W,\xi}$ is a uniformizer of
$\mathcal{O}_{W^\prime,\xi^\prime}$." -/
@[paper Lan26m "rem:vanishing-regular-pullback" "(first case)"]
theorem irreducible_stalkMap [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [AlgebraicGeometry.IsNormal X] [AlgebraicGeometry.IsNormal Y] (hp : p.IsRegular) {x : X}
    (h : coheight x = 1) (h' : coheight (p x) = 1) {ϖ : Y.presheaf.stalk (p x)}
    (hϖ : Irreducible ϖ) : Irreducible ((p.stalkMap x).hom ϖ) := by
  have := isDiscreteValuationRing_stalk_of_coheight_eq_one h
  have := isDiscreteValuationRing_stalk_of_coheight_eq_one h'
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer] at hϖ ⊢
  rw [← ((hp.coheight_eq_one_or_eq_zero h).resolve_right (by simp [h'])).2, hϖ, Ideal.map_span,
    Set.image_singleton]

end Scheme.Hom.IsRegular

end AlgebraicGeometry
