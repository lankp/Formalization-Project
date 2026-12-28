/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Ramification.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Pullback.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.StrictTransform.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.CodimensionOne
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Pullback
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Ramification.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Composition
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.ProperTrace.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.StrictTransform.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.RegularCodimensionOne
import FourierMukai.ForStacks.AlgebraicGeometry.Variety.BirationalCodimensionOne

/-!
# Squares of finite and birational morphisms

Consider a commutative square $h \circ g_Y = g \circ h_L$ of normal Noetherian schemes with `g` and
`gY` finite and `h` and `hL` proper and birational.

## Main results

* `AlgebraicGeometry.ramificationIndex_strictTransform`: the ramification indices of `g` and `gY`.
* `AlgebraicGeometry.exists_divisor_eq_principalCycle_add`: the canonical divisors of `Z` obtained
  along the two sides of the square are linearly equivalent.
* `AlgebraicGeometry.ratCartierPullback_apply_of_comp_eq`: the pullbacks of a `ℚ`-Cartier divisor
  along the two sides agree.
-/

public section

open CategoryTheory TopologicalSpace Order
open Stacks.Duality AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W V Y Z : Scheme.{u}} [IsNoetherian W] [IsNoetherian V] [IsNoetherian Y]
  [IsNoetherian Z] [IsNormal W] [IsNormal V] [IsNormal Y] [IsNormal Z]
  {g : V ⟶ W} [IsFinite g] {h : Y ⟶ W} [IsProper h] {gY : Z ⟶ Y} [IsFinite gY] {hL : Z ⟶ V}
  [IsProper hL] (hsq : gY ≫ h = hL ≫ g) (hg : IsMaximallyDominating g)
  (hh : IsBirational h) (hhL : IsBirational hL)

omit [IsNoetherian V] [IsNoetherian Z] [IsNormal V] [IsNormal Z] [IsNoetherian Y]
  [IsFinite g] [IsFinite gY] [IsProper hL] in
include hsq hg hh hhL in
/-- In a commutative square of finite morphisms `g`, `gY` and birational morphisms `h`, `hL` the
morphism `gY` is maximally dominating. -/
theorem isMaximallyDominating_of_comp_eq : IsMaximallyDominating gY := by
  refine ⟨fun ζ hζ ↦ ?_⟩
  have h1 : h (gY ζ) ∈ genericPoints W := by
    rw [← Scheme.Hom.comp_apply, hsq]
    exact hg.mapsTo (hhL.bijOn.mapsTo hζ)
  have := isIso_stalkMap_of_isIso_restrict h h.isoOpen (mem_isoOpen_of_coheight_le_one h hh
    (coheight_le_one_of_mem_genericPoints h1))
  rw [mem_genericPoints_iff_coheight_eq_zero, ← coheight_apply_of_isIso_stalkMap h (gY ζ)]
  exact coheight_eq_zero_of_mem_genericPoints h1

omit [IsNoetherian W] [IsNoetherian Y] [IsNoetherian Z] [IsNormal W] [IsNormal Y] [IsFinite g]
  [IsProper h] [IsFinite gY] in
include hsq in
/-- The image in `Y` of the strict transform of a prime divisor $P'$ of `V` lies over $g(P')$. -/
theorem apply_apply_strictTransform {x : V} (hx : coheight x = 1) :
    h (gY (strictTransform hL hhL hx)) = g x := by
  rw [← Scheme.Hom.comp_apply, hsq, Scheme.Hom.comp_apply, apply_strictTransform]

include hsq hg hh hhL in
/-- The ramification index of `gY` at the strict transform of a prime divisor $P'$ of `V` is the
ramification index of `g` at $P'$, since `h` and `hL` are isomorphisms near these points. -/
theorem ramificationIndex_strictTransform {x : V} (hx : coheight x = 1) :
    gY.ramificationIndex (strictTransform hL hhL hx) = g.ramificationIndex x := by
  let z := strictTransform hL hhL hx
  have hz : coheight z = 1 := coheight_strictTransform hL hhL hx
  have hgY := isMaximallyDominating_of_comp_eq hsq hg hh hhL
  have hw : coheight (g x) = 1 := (coheight_apply_of_isFinite g hg x).trans hx
  have e : h (gY z) = g x := apply_apply_strictTransform hsq hhL hx
  have := isIso_stalkMap_strictTransform hL hhL hx
  have : IsIso (h.stalkMap (gY z)) := isIso_stalkMap_of_isIso_restrict h h.isoOpen
    (mem_isoOpen_of_coheight_le_one h hh (e ▸ hw.le))
  obtain ⟨f, hf⟩ := exists_orderAt_eq hw 1
  have hc := hgY.comp hh.isMaximallyDominating
  have hc' := hhL.isMaximallyDominating.comp hg
  have h1 : Z.orderAt (gY.genericPullback hgY (h.genericPullback hh.isMaximallyDominating f)) z =
      Z.orderAt (hL.genericPullback hhL.isMaximallyDominating (g.genericPullback hg f)) z := by
    rw [← Scheme.Hom.genericPullback_comp gY h _ _ hc,
      ← Scheme.Hom.genericPullback_comp hL g _ _ hc',
      Scheme.Hom.genericPullback_congr hsq hc hc']
  rw [orderAt_genericPullback_eq_ramificationIndex_mul gY hgY hz
    ((coheight_apply_of_isFinite gY hgY z).trans hz), orderAt_genericPullback h, e, hf,
    orderAt_genericPullback hL, apply_strictTransform,
    orderAt_genericPullback_eq_ramificationIndex_mul g hg hx hw, hf] at h1
  exact_mod_cast (mul_one _).symm.trans (h1.trans (mul_one _))

omit [IsProper hL] in
include hsq hg in
/-- The coefficient of $h_L^*(g^*D)$ at a point `y` is the ramification index of `gY` at `y` times
the coefficient of $h^*D$ at `gY y`: both $h_L^*g^*D$ and $g_Y^*h^*D$ are the pullback of `D` along
$h \circ g_Y = g \circ h_L$. -/
theorem ratCartierPullback_apply_of_comp_eq {D : AlgebraicCycle W ℚ} (hD : IsRatCartier D)
    (hD' : IsRatCartier (finitePullback g D)) (y : Z) :
    ratCartierPullback hL hhL.isMaximallyDominating hD' y =
      gY.ramificationIndex y * ratCartierPullback h hh.isMaximallyDominating hD (gY y) := by
  have hgY := isMaximallyDominating_of_comp_eq hsq hg hh hhL
  have hc := hgY.comp hh.isMaximallyDominating
  have hc' := hhL.isMaximallyDominating.comp hg
  have h1 := ratCartierPullback_comp gY h hgY hh.isMaximallyDominating hc hD
  have h2 := ratCartierPullback_comp hL g hhL.isMaximallyDominating hg hc' hD
  have h3 (D' : AlgebraicCycle V ℚ) (hD' : IsRatCartier D') (e : ratCartierPullback g hg hD = D') :
      ratCartierPullback hL hhL.isMaximallyDominating (isRatCartier_ratCartierPullback g hg hD) =
        ratCartierPullback hL hhL.isMaximallyDominating hD' := by
    subst e; rfl
  have h4 (f : Z ⟶ W) (e : gY ≫ h = f) (hf : IsMaximallyDominating f) :
      ratCartierPullback (gY ≫ h) hc hD = ratCartierPullback f hf hD := by
    subst e; rfl
  rw [← h3 _ hD' (ratCartierPullback_eq_and_isRatCartier g hg hD).1, ← h2, ← h4 _ hsq, h1,
    (ratCartierPullback_eq_and_isRatCartier gY hgY _).1, finitePullback_apply]

omit [IsNormal W] [IsNormal Y] in
include hsq in
/-- The dualizing complexes $g_Y^!h^!\omega$ and $h_L^!g^!\omega$ are isomorphic, and two rational
sections of them differ by a unit `e` of the ring of rational functions.  Hence the canonical
divisor of $s''$ is $\operatorname{div}(e)$ plus the canonical divisor given by $s'$ and `hL`. -/
theorem exists_divisor_eq_principalCycle_add {ω : quasiCoherentDerivedCategory W}
    (hω : IsDualizingComplex ω.obj)
    (s'' : RationalSection ((properShriek gY).obj ((properShriek h).obj ω)).obj)
    (s' : RationalSection ((properShriek g).obj ω).obj) :
    ∃ e : Z.GenericFunctions, (∀ ζ, e ζ ≠ 0) ∧
      s''.divisor (isDualizingComplex_properShriek gY _ (isDualizingComplex_properShriek h ω hω)) =
        principalCycle e +
          canonicalDivisor hL hhL (isDualizingComplex_properShriek g ω hω) s' := by
  have hY := isDualizingComplex_properShriek gY _ (isDualizingComplex_properShriek h ω hω)
  have hV := isDualizingComplex_properShriek hL _ (isDualizingComplex_properShriek g ω hω)
  have key (f : Z ⟶ W) (hf : gY ≫ h = f) :
      Nonempty ((properShriek f).obj ω ≅ (properShriek gY).obj ((properShriek h).obj ω)) := by
    subst hf
    exact ⟨(existsUnique_iso_qcqsTrace_comp gY h ω).choose⟩
  obtain ⟨χ⟩ := key _ hsq
  let χ' := (ObjectProperty.ι _).mapIso
    (χ.symm ≪≫ (existsUnique_iso_qcqsTrace_comp hL g ω).choose)
  obtain ⟨e, he, hs⟩ := RationalSection.exists_eq_smul hV
    (s'.properShriek hL hhL (isDualizingComplex_properShriek g ω hω)) (s''.map χ')
  refine ⟨e, he, ?_⟩
  rw [← s''.divisor_map hY hV χ', hs, RationalSection.divisor_smul]
  rfl

end AlgebraicGeometry
