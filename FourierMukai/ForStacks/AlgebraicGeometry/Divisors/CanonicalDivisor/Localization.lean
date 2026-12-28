/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.AlgebraicGeometry.SpecToStalk
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Pullback
public import StacksFrontier.AlgebraicGeometry.Properties.Excellent
public import StacksFrontier.AlgebraicGeometry.Properties.Regular
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.BaseChange
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.Composition
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.LocalBase
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Regular
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.ProperTrace.Dualizing
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.Domination
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.StrictTransform.Basic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.GenericFibreStalk

/-!
# Canonical divisors at the centre of a prime divisor on a model

Let `h : Y ⟶ W` and `b : X ⟶ W` be proper and birational, and `y` a point of codimension one of
`Y`.  The prime divisor of `y` is also one on a proper birational scheme over the local ring of `X`
at a point `x`, its centre on `X`, and the coefficient of $K_Y$ at `y` can be computed there.

## Main results

* `AlgebraicGeometry.canonicalDivisor_pullback_apply`: canonical divisors and flat preimmersions.
* `AlgebraicGeometry.exists_canonicalDivisor_eq_fromSpecStalk`: the coefficient of $K_Y$ over the
  local ring of the centre on `X`.

## References

* [Kol13] J. Kollár, *Singularities of the minimal model program*, 2.10.

## Tags

canonical divisor, centre, local ring, discrepancy
-/

public section

open CategoryTheory CategoryTheory.Limits IsLocalRing Order Stacks.Duality

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

section

variable {W W' Y Y' : Scheme.{u}} [IsNoetherian W] [IsNoetherian W'] [IsNoetherian Y]
  [IsNoetherian Y'] [IsNormal W] [IsNormal W'] [IsNormal Y] [IsNormal Y']
  {ω : quasiCoherentDerivedCategory W}

/-- The canonical divisor of the base change of `h` along a flat preimmersion `p` has at `y` the
coefficient of the canonical divisor of `h` at the image of `y`. -/
theorem canonicalDivisor_pullback_apply {p' : Y' ⟶ Y} {h' : Y' ⟶ W'} {h : Y ⟶ W} {p : W' ⟶ W}
    [Flat p] [IsPreimmersion p] [IsProper h] [IsProper h'] (sq : IsPullback p' h' h p)
    (hh : IsBirational h) (hh' : IsBirational h') (hω : IsDualizingComplex ω.obj)
    (hω' : IsDualizingComplex ((pullbackQCoh p).obj ω).obj) (s : RationalSection ω.obj) (y : Y') :
    canonicalDivisor h' hh' hω' (s.pullback p) y = canonicalDivisor h hh hω s (p' y) := by
  have : Flat p' := MorphismProperty.of_isPullback sq.flip ‹_›
  have : IsPreimmersion p' := MorphismProperty.of_isPullback sq.flip ‹_›
  have := isIso_stalkMap_of_flat_of_isPreimmersion p' y
  rw [canonicalDivisor_pullback sq hh hh' hω hω' s]
  exact RationalSection.divisor_pullback_apply _ (isDualizingComplex_properShriek h ω hω) _ _ y

end

variable {A : CommRingCat.{u}} [IsNoetherian (Spec A)] [IsNormal (Spec A)] {X Y : Scheme.{u}}
  [IsNoetherian X] [IsNormal X] [IsNoetherian Y] [IsNormal Y]
  {ω : quasiCoherentDerivedCategory (Spec A)}

/-- The canonical divisor depends only on the morphism. -/
private theorem canonicalDivisor_congr {h h' : Y ⟶ Spec A} [IsProper h] [IsProper h'] (e : h = h')
    (hh : IsBirational h) (hh' : IsBirational h') (hω : IsDualizingComplex ω.obj)
    (s : RationalSection ω.obj) (y : Y) :
    canonicalDivisor h hh hω s y = canonicalDivisor h' hh' hω s y := by
  subst e
  rfl

omit [IsNoetherian (Spec A)] [IsNormal (Spec A)] in
/-- Points at which a morphism over $\operatorname{Spec} A$ is an isomorphism of local rings have
isomorphic local rings over `A`. -/
private theorem exists_ringEquiv_stalk {Y Y' : Scheme.{u}} (q : Y' ⟶ Y) (h : Y ⟶ Spec A) {y' : Y'}
    {y : Y} (hq : q y' = y) [IsIso (q.stalkMap y')] :
    ∃ e : Y.presheaf.stalk y ≃+* Y'.presheaf.stalk y',
      ∀ a : A, e (h.specToStalk y a) = (q ≫ h).specToStalk y' a := by
  subst hq
  refine ⟨(asIso (q.stalkMap y')).commRingCatIsoToRingEquiv, fun a ↦ ?_⟩
  exact (ConcreteCategory.congr_hom (Scheme.Hom.specToStalk_comp q h y') a).symm

/-- Let $h \colon Y \to \operatorname{Spec} A$ and $b \colon X \to \operatorname{Spec} A$ be proper
and birational, `A` excellent, `X` regular, and `y` a point of codimension one of `Y`.  There are a
point `x` of `X` over `h y`, the centre of the prime divisor of `y`, a proper birational $h_1$ from
a normal Noetherian scheme to $\operatorname{Spec} \mathcal{O}_{X,x}$ and a point $y_1$ of its
source over the closed point, with the same local ring as `y`, such that the canonical divisors
defined by the same rational section have the same coefficients at `y` and $y_1$.

This is the passage from a variety to a blowup in [Kol13, 2.10]. -/
theorem exists_canonicalDivisor_eq_fromSpecStalk (hA : IsExcellentScheme (Spec A))
    (hX : IsRegular X) (h : Y ⟶ Spec A) (b : X ⟶ Spec A) [IsProper h] [IsProper b]
    (hh : IsBirational h) (hb : IsBirational b) (hω : IsDualizingComplex ω.obj)
    (s : RationalSection ω.obj) {y : Y} (hy : coheight y = 1) :
    ∃ (x : X) (_ : IsNormal (Spec (X.presheaf.stalk x))) (Y₁ : Scheme.{u})
      (_ : IsNoetherian Y₁) (_ : IsNormal Y₁)
      (h₁ : Y₁ ⟶ Spec (X.presheaf.stalk x)) (_ : IsProper h₁) (hh₁ : IsBirational h₁)
      (hω₁ : IsDualizingComplex
        ((pullbackQCoh (X.fromSpecStalk x)).obj ((properShriek b).obj ω)).obj)
      (y₁ : Y₁) (e : Y.presheaf.stalk y ≃+* Y₁.presheaf.stalk y₁),
      b x = h y ∧ h₁ y₁ = closedPoint (X.presheaf.stalk x) ∧
        (∀ a : A, h₁.specToStalk y₁ (b.specToStalk x a) = e (h.specToStalk y a)) ∧
          canonicalDivisor h₁ hh₁ hω₁ ((s.properShriek b hb hω).pullback (X.fromSpecStalk x)) y₁ =
            canonicalDivisor h hh hω s y := by
  obtain ⟨Y₃, _, _, g₁, g₂, _, _, hg₁, hg₂, hg⟩ := exists_isNormal_isBirational_comp_eq hA h b hh hb
  obtain ⟨y₃, hy₃, hiso, hK⟩ : ∃ y₃ : Y₃, g₁ y₃ = y ∧ IsIso (g₁.stalkMap y₃) ∧
      canonicalDivisor (g₁ ≫ h) (hg₁.comp hh) hω s y₃ = canonicalDivisor h hh hω s y := by
    refine ⟨strictTransform g₁ hg₁ hy, apply_strictTransform g₁ hg₁ hy,
      isIso_stalkMap_strictTransform g₁ hg₁ hy, ?_⟩
    rw [canonicalDivisor_comp g₁ h hg₁ hh, canonicalDivisor_strictTransform]
    rfl
  have hK₂ : canonicalDivisor g₂ hg₂ (isDualizingComplex_properShriek b ω hω)
      (s.properShriek b hb hω) y₃ = canonicalDivisor h hh hω s y := by
    rw [← hK, ← canonicalDivisor_comp g₂ b hg₂ hb]
    exact canonicalDivisor_congr hg.symm _ _ hω s y₃
  have hD : (logCanonicalDivisor (isDualizingComplex_properShriek b ω hω)
      (s.properShriek b hb hω) 0).IsWeilDivisor := by
    rw [logCanonicalDivisor, add_zero]
    exact (RationalSection.isWeilDivisor_divisor _ _).toRat
  obtain ⟨Y₁, _, _, p', h₁, _, hh₁, sq, y₁, hy₁, hc, hiso', -⟩ :=
    exists_discrepancy_fromSpecStalk_eq (Δ := 0) g₂ hg₂ (isDualizingComplex_properShriek b ω hω)
      (s.properShriek b hb hω) (isRatCartier_of_isRegular hX hD) y₃
  have : IsIso ((p' ≫ g₁).stalkMap y₁) := by
    have : IsIso (g₁.stalkMap (p' y₁)) := hy₁.symm ▸ hiso
    rw [Scheme.Hom.stalkMap_comp]
    exact IsIso.comp_isIso' this (hiso')
  obtain ⟨e, he⟩ := exists_ringEquiv_stalk (p' ≫ g₁) h (y' := y₁) ((congrArg g₁ hy₁).trans hy₃)
  refine ⟨g₂ y₃, inferInstance, Y₁, ‹_›, ‹_›, h₁, ‹_›, hh₁,
    isDualizingComplex_pullbackQCoh_fromSpecStalk _ (isDualizingComplex_properShriek b ω hω), y₁, e,
    ?_, hc, fun a ↦ ?_, ?_⟩
  · exact (congrArg (fun q ↦ q y₃) hg).symm.trans (congrArg h hy₃)
  · rw [he, ← CommRingCat.comp_apply, ← Scheme.Hom.specToStalk_comp_specMap,
      Scheme.Hom.specMap_specToStalk, ← sq.w_assoc, ← hg, Category.assoc]
  · rw [canonicalDivisor_pullback_apply sq hg₂ hh₁ (isDualizingComplex_properShriek b ω hω), hy₁,
      hK₂]

end AlgebraicGeometry
