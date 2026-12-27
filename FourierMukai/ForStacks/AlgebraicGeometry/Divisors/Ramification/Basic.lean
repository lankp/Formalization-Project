/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Ramification.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Pullback.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Sections
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.GoingDownNormal
import StacksFrontier.AlgebraicGeometry.Properties.NormalStalkDvr

/-!
# Prime divisors, ramification indices and divisors under finite morphisms

Let $g\colon V \to W$ be a finite morphism of normal locally Noetherian schemes which maps generic
points to generic points.  The points of codimension one of $V$ are those which lie over the points
of codimension one of $W$.  The ramification index $r$ of $g$ at such a point is the ramification
index of the extension of discrete valuation rings, and orders of rational functions are multiplied
by $r$.

## Main results

* `AlgebraicGeometry.coheight_apply_of_isFinite`: a finite morphism preserves codimensions.
* `AlgebraicGeometry.finite_setOf_coheight_eq_one_and_exists`: the prime divisors over a given one.
* `AlgebraicGeometry.orderAt_genericPullback_eq_ramificationIndex_mul`: orders are multiplied by the
  ramification index.
* `AlgebraicGeometry.ratCartierPullback_eq_and_isRatCartier`: the two definitions of the pullback of
  a `ℚ`-Cartier divisor agree.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.16 (2).
* [Stacks Project](https://stacks.math.columbia.edu), Tags 00GT, 00H8.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Order Topology
open Stacks.DiscreteValuationRing.Ramification

universe u

namespace AlgebraicGeometry

variable {W V : Scheme.{u}} (g : V ⟶ W)

/-! ### Codimensions -/

/-- A morphism along which generalizations lift does not lower the codimension of a point. -/
theorem coheight_apply_le_of_generalizingMap (hg : GeneralizingMap g) (x : V) :
    coheight (g x) ≤ coheight x := by
  have key (n : ℕ) : ∀ x : V, (n : ℕ∞) ≤ coheight (g x) → (n : ℕ∞) ≤ coheight x := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro x hx
      obtain ⟨p, hp, hn⟩ := exists_series_of_le_coheight (g x) hx
      have h0 : p.length ≠ 0 := by lia
      have hlt : g x < (p.tail h0).head := hp ▸ p.strictMono (Fin.mk_lt_mk.2 one_pos)
      obtain ⟨z, hz, hzx⟩ := hg (Scheme.le_iff_specializes.1 hlt.le)
      have hxz : x < z := lt_of_le_not_ge hz fun h ↦
        (hzx ▸ hlt).not_ge ((Scheme.le_iff_specializes.1 h).map g.continuous)
      have h1 : (n : ℕ∞) ≤ coheight z := ih z (hzx ▸ by
        simpa [hn] using length_le_coheight_head (p := p.tail h0))
      push_cast
      exact (add_le_add_left h1 1).trans (coheight_add_one_le hxz)
  exact ENat.forall_natCast_le_iff_le.1 fun n hn ↦ key n x hn

/-- A finite morphism is strictly monotone for specialization, since its fibres are discrete. -/
theorem strictMono_of_isFinite [IsFinite g] : StrictMono g := by
  intro x y hxy
  have h := Scheme.le_iff_specializes.1 hxy.le
  refine lt_of_le_not_ge (h.map g.continuous) fun h' ↦ hxy.not_ge ?_
  have e : g y = g x := ((h.map g.continuous).antisymm h').eq
  exact ((g.isDiscrete_preimage_singleton (g x)).eq_of_specializes h e rfl).le

/-- Points over a given point: if `w` lies in the closure of `g η`, then the closure of `η` contains
a point over `w`. -/
theorem exists_specializes_apply_eq_of_isFinite [IsFinite g] {η : V} {w : W} (hw : g η ⤳ w) :
    ∃ x, η ⤳ x ∧ g x = w := by
  have h := closure_minimal (s := {g η}) (t := g '' closure {η})
    (Set.singleton_subset_iff.2 ⟨η, subset_closure rfl, rfl⟩)
    (g.isClosedMap _ (isClosed_closure (s := {η}))) hw.mem_closure
  exact h.imp fun x hx ↦ ⟨specializes_iff_mem_closure.2 hx.1, hx.2⟩

section Finite

variable [IsNormal W] [IsLocallyNoetherian W] [IsNormal V] [IsLocallyNoetherian V]
  (hg : Set.MapsTo g (genericPoints V) (genericPoints W))

include hg in
/-- **Lemma 9.16 (2)** (`lem:vanishing-hurwitz`), images of prime divisors.

Source statement: "The image of every prime divisor $P^\prime$ of $V$ is a prime divisor
$g(P^\prime)$ of $W$."

A finite morphism is closed, so the image is the closure of `g x`, for the generic point `x` of
$P^\prime$; the statement is that `g x` has the codimension of `x`, for every point `x`.  The
normalization of the print is a finite morphism which maps generic points to generic points. -/
@[paper Lan26m "lem:vanishing-hurwitz" "(2, images of prime divisors)"]
theorem coheight_apply_of_isFinite [IsFinite g] (x : V) : coheight (g x) = coheight x :=
  le_antisymm (coheight_apply_le_of_generalizingMap g
      (generalizingMap_base_of_isIntegralHom_of_isNormal g hg) x)
    (coheight_le_coheight_apply_of_strictMono g (strictMono_of_isFinite g) x)

include hg in
/-- **Lemma 9.16 (2)** (`lem:vanishing-hurwitz`), prime divisors over a prime divisor.

Source statement: "For every prime divisor $P$ of $W$, the set of prime divisors $P^\prime$ of $V$
with $g(P^\prime) = P$ is finite, and it contains a prime divisor of every $V_i$."

Here `w` is the generic point of `P` and `η` that of $V_i$.  If `W` is integral, as in the print,
then `g` maps `η` to the generic point of `W`, which specializes to `w`. -/
@[paper Lan26m "lem:vanishing-hurwitz" "(2, prime divisors over a prime divisor)"]
theorem finite_setOf_coheight_eq_one_and_exists [IsFinite g] {w : W} (hw : coheight w = 1) :
    {x : V | coheight x = 1 ∧ g x = w}.Finite ∧
      ∀ η ∈ genericPoints V, g η ⤳ w → ∃ x, coheight x = 1 ∧ η ⤳ x ∧ g x = w := by
  refine ⟨(g.finite_preimage_singleton w).subset fun x hx ↦ hx.2, fun η _ h ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := exists_specializes_apply_eq_of_isFinite g h
  exact ⟨x, (coheight_apply_of_isFinite g hg x).symm.trans hw, hx, rfl⟩

/-! ### Ramification indices -/

variable (A B K L : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CommRing B]
  [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B] [FaithfulSMul A B] [Field K] [Algebra A K]
  [IsFractionRing A K] [Field L] [Algebra B L] [IsFractionRing B L]

/-- Under an extension of discrete valuation rings, orders are multiplied by the ramification
index. -/
theorem _root_.Stacks.DiscreteValuationRing.Ramification.ordFrac_map (φ : K →+* L)
    (hφ : ∀ a : A, φ (algebraMap A K a) = algebraMap B L (algebraMap A B a)) {x : K} (hx : x ≠ 0) :
    Ring.ordFrac B (φ x) = Ring.ordFrac A x ^ ramificationIdx A B := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have h1 : Ring.ordFrac B (φ (algebraMap A K ϖ)) = WithZero.exp 1 ^ ramificationIdx A B := by
    have h0 : algebraMap A B ϖ ≠ 0 := by simpa using hϖ.ne_zero
    rw [hφ, Ring.ordFrac_eq_ord _ h0, Ring.ordMonoidWithZeroHom_eq_coe B (by simpa using h0)
      ((Ring.ord_eq_addVal _).trans (addVal_algebraMap_eq_ramificationIdx A B ϖ hϖ)),
      ← WithZero.exp_nsmul, nsmul_one]
    rfl
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ hx
  rw [Units.smul_def, Algebra.smul_def, map_mul, map_mul, map_mul, map_zpow₀, map_zpow₀, map_zpow₀,
    h1, Ring.ordFrac_irreducible hϖ, hφ, Ring.ordFrac_of_isUnit u.isUnit,
    Ring.ordFrac_of_isUnit (u.isUnit.map (algebraMap A B)), one_mul, one_mul, ← zpow_natCast,
    ← zpow_natCast, zpow_comm]

omit [IsNormal V] [IsLocallyNoetherian V] [IsLocallyNoetherian W] in
include hg in
/-- A morphism of normal schemes which maps generic points to generic points is injective on local
rings. -/
theorem injective_stalkMap_of_mapsTo_genericPoints (x : V) :
    Function.Injective (g.stalkMap x) := by
  have s := V.componentGenericPoint_specializes x
  have hη := hg (V.componentGenericPoint x).2
  let : Field (W.presheaf.stalk (g (V.componentGenericPoint x).1)) :=
    (Scheme.isField_stalk_of_mem_genericPoints hη).toField
  have h1 : Function.Injective (g.stalkMap (V.componentGenericPoint x).1) :=
    RingHom.injective (g.stalkMap (V.componentGenericPoint x).1).hom
  refine Function.Injective.of_comp (f := V.presheaf.stalkSpecializes s) ?_
  convert h1.comp (Scheme.injective_stalkSpecializes_of_mem_genericPoints hη (s.map g.continuous))
    using 1
  exact funext fun a ↦ (g.stalkSpecializes_stalkMap_apply _ x s a).symm

include hg in
/-- **Lemma 9.16 (2)** (`lem:vanishing-hurwitz`), ramification indices are positive.

Source statement: "Then $r_{P^\prime} \geq 1$". -/
@[paper Lan26m "lem:vanishing-hurwitz" "(2, ramification indices are positive)"]
theorem one_le_ramificationIndex {x : V} (hx : coheight x = 1) (hgx : coheight (g x) = 1) :
    1 ≤ g.ramificationIndex x := by
  let : Algebra (W.presheaf.stalk (g x)) (V.presheaf.stalk x) := (g.stalkMap x).hom.toAlgebra
  have := isDiscreteValuationRing_stalk_of_coheight_eq_one hx
  have := isDiscreteValuationRing_stalk_of_coheight_eq_one hgx
  have : FaithfulSMul (W.presheaf.stalk (g x)) (V.presheaf.stalk x) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (injective_stalkMap_of_mapsTo_genericPoints g hg x)
  have : IsLocalHom (algebraMap (W.presheaf.stalk (g x)) (V.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (g.stalkMap x).hom)
  exact one_le_ramificationIdx _ _

include hg in
/-- The valuation of the image of a function is the power of its valuation by the ramification
index. -/
theorem genericOrdHom_stalkMap_eq_pow {η x : V} (hη : η ∈ genericPoints V)
    (hη' : g η ∈ genericPoints W) (s : η ⤳ x) (hx : coheight x = 1) (hgx : coheight (g x) = 1)
    {f : W.presheaf.stalk (g η)} (hf : f ≠ 0) :
    Scheme.genericOrdHom hη s hx (g.stalkMap η f) =
      Scheme.genericOrdHom hη' (s.map g.continuous) hgx f ^ g.ramificationIndex x := by
  let : Algebra (W.presheaf.stalk (g x)) (V.presheaf.stalk x) := (g.stalkMap x).hom.toAlgebra
  let : Algebra (W.presheaf.stalk (g x)) (W.presheaf.stalk (g η)) :=
    (W.presheaf.stalkSpecializes (s.map g.continuous)).hom.toAlgebra
  let : Algebra (V.presheaf.stalk x) (V.presheaf.stalk η) :=
    (V.presheaf.stalkSpecializes s).hom.toAlgebra
  have := Scheme.isFractionRing_stalk_of_mem_genericPoints hη s
  have := Scheme.isFractionRing_stalk_of_mem_genericPoints hη' (s.map g.continuous)
  have := isDiscreteValuationRing_stalk_of_coheight_eq_one hx
  have := isDiscreteValuationRing_stalk_of_coheight_eq_one hgx
  let : Field (W.presheaf.stalk (g η)) := IsFractionRing.toField (W.presheaf.stalk (g x))
  let : Field (V.presheaf.stalk η) := IsFractionRing.toField (V.presheaf.stalk x)
  have : FaithfulSMul (W.presheaf.stalk (g x)) (V.presheaf.stalk x) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (injective_stalkMap_of_mapsTo_genericPoints g hg x)
  exact ordFrac_map _ _ _ _ (g.stalkMap η).hom (g.stalkSpecializes_stalkMap_apply η x s) hf

/-- **Lemma 9.16 (2)** (`lem:vanishing-hurwitz`), orders under a finite morphism.

Source statement: "Given a prime divisor $P^\prime$ of $V$, let $\pi$ be a uniformizer of the local
ring of $W$ at the generic point of $g(P^\prime)$.  The ramification index of $g$ at $P^\prime$ is
$r_{P^\prime} := \operatorname{ord}_{P^\prime}(g^\ast\pi)$.  Then [...]
$\operatorname{ord}_{P^\prime}(g^\ast f) = r_{P^\prime}\operatorname{ord}_{g(P^\prime)}(f)$ for
every nonzero rational function $f$ on $W$."

The ramification index is AxiomMath's, of the extension of local rings; the definition of the print
is the case $f = \pi$. -/
@[paper Lan26m "lem:vanishing-hurwitz" "(2, orders of rational functions)"]
theorem orderAt_genericPullback_eq_ramificationIndex_mul {x : V} (hx : coheight x = 1)
    (hgx : coheight (g x) = 1) (f : W.GenericFunctions) :
    V.orderAt (g.genericPullback hg f) x = g.ramificationIndex x * W.orderAt f (g x) := by
  have s := V.componentGenericPoint_specializes x
  have hη := hg (V.componentGenericPoint x).2
  rw [Scheme.orderAt_eq _ hx _ s, Scheme.orderAt_eq f hgx ⟨_, hη⟩ (s.map g.continuous),
    Scheme.Hom.genericPullback_apply]
  by_cases h0 : f ⟨_, hη⟩ = 0
  · simp [h0]
  rw [genericOrdHom_stalkMap_eq_pow g hg (V.componentGenericPoint x).2 hη s hx hgx h0]
  obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.1
    (Scheme.genericOrdHom_ne_zero hη (s.map g.continuous) hgx h0)
  rw [← ha, ← WithZero.coe_pow, WithZero.unzeroD_coe, WithZero.unzeroD_coe, toAdd_pow, nsmul_eq_mul]

/-! ### The pullback of a divisor -/

omit [IsNormal W] [IsLocallyNoetherian W] [IsNormal V] [IsLocallyNoetherian V] in
@[simp]
theorem finitePullback_apply [IsFinite g] (D : AlgebraicCycle W ℚ) (x : V) :
    finitePullback g D x = g.ramificationIndex x * D (g x) := rfl

include hg in
/-- The pullback of a Weil divisor is a Weil divisor. -/
theorem isWeilDivisor_finitePullback [IsFinite g] {D : AlgebraicCycle W ℚ} (hD : D.IsWeilDivisor) :
    (finitePullback g D).IsWeilDivisor := fun x hx ↦
  (coheight_apply_of_isFinite g hg x).symm.trans (hD (right_ne_zero_of_mul hx))

/-- For a `ℚ`-Cartier divisor the pullback under a finite morphism is that of Definition 9.2 (2). -/
theorem ratCartierPullback_eq_finitePullback [IsFinite g] {D : AlgebraicCycle W ℚ}
    (hD : IsRatCartier D) : ratCartierPullback g hg hD = finitePullback g D := by
  ext x
  obtain ⟨n, hn, h⟩ := id hD
  obtain ⟨U, ψ, hU, hψ⟩ := h (g x)
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  refine mul_left_cancel₀ hn0 ?_
  rw [(isLocalEquation_ratCartierPullback g hg hD hψ).mul_apply_eq x hU, finitePullback_apply,
    mul_left_comm, hψ.mul_apply_eq _ hU]
  by_cases hx : coheight x = 1
  · rw [orderAt_genericPullback_eq_ramificationIndex_mul g hg hx
      ((coheight_apply_of_isFinite g hg x).trans hx)]
    push_cast
    rfl
  · rw [Scheme.orderAt_of_coheight_ne_one _ hx, Scheme.orderAt_of_coheight_ne_one _
      ((coheight_apply_of_isFinite g hg x).trans_ne hx), Int.cast_zero, mul_zero]

/-- **Lemma 9.16 (2)** (`lem:vanishing-hurwitz`), the pullback of a `ℚ`-Cartier divisor.

Source statement: "If $D$ is $\mathbb{Q}$-Cartier, then $g^\ast D$ is the pullback of
Definition 9.2 (2), and it is $\mathbb{Q}$-Cartier." -/
@[paper Lan26m "lem:vanishing-hurwitz" "(2, pullback of a Q-Cartier divisor)"]
theorem ratCartierPullback_eq_and_isRatCartier [IsFinite g] {D : AlgebraicCycle W ℚ}
    (hD : IsRatCartier D) :
    ratCartierPullback g hg hD = finitePullback g D ∧ IsRatCartier (finitePullback g D) :=
  have h := ratCartierPullback_eq_finitePullback g hg hD
  ⟨h, h ▸ isRatCartier_ratCartierPullback g hg hD⟩

end Finite

end AlgebraicGeometry
