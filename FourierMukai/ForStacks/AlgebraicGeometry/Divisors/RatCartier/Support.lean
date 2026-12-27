/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Sections
public import FourierMukai.Tags.Attribute
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Basic

/-!
# The support of an effective `ℚ`-Cartier divisor

Let `E` be an effective `ℚ`-Cartier divisor on a normal locally Noetherian scheme `W`, with
$nE|_\Omega = \operatorname{div}(g)$ on an open subset `Ω`.  Then `g` is regular on `Ω`, and the
support of `E` is the set of the points of `Ω` at which `g` is not a unit.  Hence the support of a
pullback of `E` is the inverse image of the support of `E`.

## Main results

* `AlgebraicGeometry.IsLocalEquation.exists_section`: `g` is regular on `Ω`.
* `AlgebraicGeometry.IsLocalEquation.isUnit_germ_iff`: `g` is a unit exactly outside the support.
* `AlgebraicGeometry.closedSupport_ratCartierPullback`: the support of a pullback.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 10.13.

## Tags

Cartier divisor, effective divisor, support, pullback
-/

@[expose] public section

open CategoryTheory TopologicalSpace Order

universe u

namespace AlgebraicGeometry

variable {W Y : Scheme.{u}} {n : ℕ} {Ω : W.Opens} {g : W.GenericFunctions}

/-- The pullback of the section given by a rational function is given by the pullback of the
function. -/
theorem Scheme.Hom.germ_app_eq_genericPullback (h : Y ⟶ W)
    (hh : Set.MapsTo h (genericPoints Y) (genericPoints W)) {s : Γ(W, Ω)}
    (hs : ∀ (η : genericPoints W) (hη : η.1 ∈ Ω), W.presheaf.germ Ω η.1 hη s = g η)
    (η : genericPoints Y) (hη : η.1 ∈ h ⁻¹ᵁ Ω) :
    Y.presheaf.germ (h ⁻¹ᵁ Ω) η.1 hη (h.app Ω s) = h.genericPullback hh g η := by
  rw [Scheme.Hom.genericPullback_apply, ← hs ⟨h η.1, hh η.2⟩ hη]
  exact (Scheme.Hom.germ_stalkMap_apply h Ω η.1 hη s).symm

variable [IsNormal W] [IsLocallyNoetherian W] {E : AlgebraicCycle W ℚ}

/-- **Lemma 10.13** (`lem:klt-models-support`), the first claim: a local equation of an effective
divisor is regular.

Source statement: "Let $W$ be a normal Noetherian scheme and $E$ an effective $\mathbb{Q}$-Cartier
$\mathbb{Q}$-divisor on $W$. Suppose that $n \geq 1$ is an integer such that $nE$ is a Cartier
divisor. Define $g$ to be a rational function on an open subset $\Omega \subseteq W$ with
$nE|_\Omega = \operatorname{div}(g)$. Then $g$ is regular on $\Omega$." -/
@[paper Lan26m "lem:klt-models-support" "(regular)"]
theorem IsLocalEquation.exists_section (hg : IsLocalEquation E n Ω g) (hE : 0 ≤ E) :
    ∃ s : Γ(W, Ω), ∀ (η : genericPoints W) (hη : η.1 ∈ Ω),
      W.presheaf.germ Ω η.1 hη s = g η := by
  refine (Scheme.exists_section_iff_forall_orderAt_nonneg Ω g).2 fun x hx _ ↦ ?_
  have h : (0 : ℚ) ≤ W.orderAt g x := by
    rw [← hg.mul_apply_eq x hx]
    exact mul_nonneg n.cast_nonneg (hE x)
  exact_mod_cast h

/-- **Lemma 10.13** (`lem:klt-models-support`), the second claim: the local equation `g` is a unit
in the local ring at a point `w` of `Ω` if and only if `w` is not in the support of `E`.  Here `s`
is the section of the structure sheaf given by `g`.

Source statement: "Moreover, for a point $w \in \Omega$, the function $g$ is a unit in
$\mathcal{O}_{W,w}$ if, and only if, $w \not\in \operatorname{Supp}(E)$." -/
@[paper Lan26m "lem:klt-models-support" "(units)"]
theorem IsLocalEquation.isUnit_germ_iff (hg : IsLocalEquation E n Ω g) (hn : 0 < n) {s : Γ(W, Ω)}
    (hs : ∀ (η : genericPoints W) (hη : η.1 ∈ Ω), W.presheaf.germ Ω η.1 hη s = g η) {w : W}
    (hw : w ∈ Ω) : IsUnit (W.presheaf.germ Ω w hw s) ↔ w ∉ E.closedSupport := by
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [AlgebraicCycle.mem_closedSupport_iff]
  constructor
  · rintro hu ⟨x, hx, h⟩
    have hxΩ : x ∈ Ω := h.mem_open Ω.isOpen hw
    have hux : IsUnit (W.presheaf.germ Ω x hxΩ s) := by
      rw [← W.presheaf.germ_stalkSpecializes_apply hw h]
      exact hu.map _
    have h0 := hg.mul_apply_eq x hxΩ
    rw [Scheme.orderAt_eq_zero_of_isUnit hux ?_, Int.cast_zero, mul_eq_zero] at h0
    · exact h0.elim hn0 hx
    · rw [W.presheaf.germ_stalkSpecializes_apply]
      exact hs _ _
  · intro h
    let η := W.componentGenericPoint w
    have hη : (η : W) ⤳ w := W.componentGenericPoint_specializes w
    obtain ⟨u, rfl⟩ := Scheme.isUnit_iff_forall_ne_zero.2 hg.ne_zero
    obtain ⟨t, ht⟩ := Scheme.mem_range_stalkSpecializes_of_forall_orderAt_nonneg
      (f := (↑u⁻¹ : W.GenericFunctions)) hη fun x _ hxw ↦ by
        have h0 := hg.mul_apply_eq x (hxw.mem_open Ω.isOpen hw)
        rw [not_not.1 fun hx ↦ h ⟨x, hx, hxw⟩, mul_zero] at h0
        rw [Scheme.orderAt_units_inv, Int.cast_eq_zero.1 h0.symm, neg_zero]
    refine IsUnit.of_mul_eq_one t ?_
    let : Algebra (W.presheaf.stalk w) (W.presheaf.stalk η.1) :=
      (W.presheaf.stalkSpecializes hη).hom.toAlgebra
    have := Scheme.isFractionRing_stalk_of_mem_genericPoints η.2 hη
    refine IsFractionRing.injective (W.presheaf.stalk w) (W.presheaf.stalk η.1) ?_
    change W.presheaf.stalkSpecializes hη _ = W.presheaf.stalkSpecializes hη 1
    rw [map_mul, map_one, ht, W.presheaf.germ_stalkSpecializes_apply, hs]
    exact congrFun u.mul_inv η

variable [IsNormal Y] [IsLocallyNoetherian Y] (h : Y ⟶ W)
  (hh : Set.MapsTo h (genericPoints Y) (genericPoints W))

/-- **Lemma 10.13** (`lem:klt-models-support`), the third claim: the support of the pullback of an
effective `ℚ`-Cartier divisor is the inverse image of its support.

Source statement: "Furthermore, $\operatorname{Supp}(h^\ast E) = |h|^{-1}(\operatorname{Supp}(E))$
for every morphism $h\colon Y \to W$ from a normal Noetherian scheme which maps every generic point
of $Y$ to a generic point of $W$." -/
@[paper Lan26m "lem:klt-models-support" "(pullbacks)"]
theorem closedSupport_ratCartierPullback (hC : IsRatCartier E) (hE : 0 ≤ E) :
    ((ratCartierPullback h hh hC).closedSupport : Set Y) = h ⁻¹' E.closedSupport := by
  obtain ⟨n, hn, hloc⟩ := id hC
  ext y
  obtain ⟨Ω, g, hy, hg⟩ := hloc (h y)
  obtain ⟨s, hs⟩ := hg.exists_section hE
  have h1 := (isLocalEquation_ratCartierPullback h hh hC hg).isUnit_germ_iff hn
    (h.germ_app_eq_genericPullback hh hs) (w := y) hy
  rw [← Scheme.Hom.germ_stalkMap_apply h Ω y hy s, isUnit_map_iff,
    hg.isUnit_germ_iff hn hs hy] at h1
  exact not_iff_not.1 h1.symm

end AlgebraicGeometry
