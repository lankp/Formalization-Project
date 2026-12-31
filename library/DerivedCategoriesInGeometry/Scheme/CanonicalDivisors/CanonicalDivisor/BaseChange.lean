/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.CanonicalDivisor.Defs
public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.RationalSection.Pullback
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.DualizingOpenImmersion
public import Preliminaries.Tags.Attribute
public import SchemeTheory.Varieties.NormalizationBaseChangeBirational.Basic
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.CanonicalDivisor.Basic
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedImmersionUpperShriekDualizing
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Basic
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.StalkMaps.BaseChange
import SchemeTheory.Schemes.Modules.StalkSpecialization.Basic

/-!
# Canonical divisors defined by the same rational section: flat base change

## Main results

* `AlgebraicGeometry.canonicalDivisor_pullback`: the canonical divisor of a flat base change of `h`
  and the pullback of `s` is the one of the pullback of $h^!\omega$ and $s_Y$.
* `AlgebraicGeometry.canonicalDivisor_morphismRestrict`: the restriction to an open subscheme.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.10 (2).
-/

public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Duality DCAG.ModuleSkyscraper AlgebraicGeometry.Scheme.Modules

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

/-- The values of a rational section at equal generic points correspond to each other under the
specialization map. -/
theorem RationalSection.exists_specializationMap_val {W : Scheme.{u}}
    {ω : DerivedCategory W.Modules} (s : RationalSection ω) {η η' : genericPoints W} (e : η = η')
    (h : η.1 ⤳ η'.1) :
    ∃ d : s.degree η' = s.degree η, d ▸ specializationMap _ h (s.val η') = s.val η := by
  subst e
  exact ⟨rfl, specializationMap_rfl _ _ _⟩

variable {W W' Y Y' : Scheme.{u}} [IsNoetherian W] [IsNoetherian W'] [IsNoetherian Y]
  [IsNoetherian Y'] {ω : quasiCoherentDerivedCategory W} {p' : Y' ⟶ Y} {h' : Y' ⟶ W'} {h : Y ⟶ W}
  {p : W' ⟶ W}

/-- If the pullback of $\omega$ along the flat morphism `p` is a dualizing complex, then so is the
pullback of $h^!\omega$ along the base change of `p`: the latter is $(h')^!\mathbf{L}p^*\omega$. -/
theorem isDualizingComplex_pullbackQCoh_properShriek [Flat p] [IsProper h] [IsProper h']
    (sq : IsPullback p' h' h p)
    (hω : IsDualizingComplex ω.obj) (hω' : IsDualizingComplex ((pullbackQCoh p).obj ω).obj) :
    IsDualizingComplex ((pullbackQCoh p').obj ((properShriek h).obj ω)).obj := by
  obtain ⟨α, -⟩ := exists_iso_pullbackQCoh_map_qcqsTrace sq ω
    (isBoundedBelow_of_isDualizingComplex _ hω)
  exact isDualizingComplex_of_iso ((ObjectProperty.ι _).mapIso α.symm)
    (isDualizingComplex_properShriek h' _ hω')

/-- If the rational section `s'` of `G` corresponds to `s` under a morphism $t \colon \mathbf{R}h_*G
\to \omega$, then the pullback of `s'` corresponds to the pullback of `s` under the morphism
$\mathbf{R}h'_*\mathbf{L}(p')^*G \to \mathbf{L}p^*\omega$ given by `t` and base change. -/
theorem exists_isTraceLift_pullback [Flat p] [Flat p'] (sq : IsPullback p' h' h p)
    (hh : IsBirational h) (hh' : IsBirational h') {G : quasiCoherentDerivedCategory Y}
    {t : (pushforwardQCoh h).obj G ⟶ ω}
    {t' : (pushforwardQCoh h').obj ((pullbackQCoh p').obj G) ⟶ (pullbackQCoh p).obj ω}
    (ht : (pullbackQCoh p).map t = baseChangeQCoh sq G ≫ t') {s : RationalSection ω.obj}
    {s' : RationalSection G.obj}
    (hs : ∀ ζ : genericPoints Y, ∃ e : s'.degree ζ = s.degree ⟨h ζ.1, hh.bijOn.mapsTo ζ.2⟩,
      IsTraceLift h t ζ.1 _ (e ▸ s'.val ζ) (s.val ⟨h ζ.1, hh.bijOn.mapsTo ζ.2⟩))
    (ζ : genericPoints Y') :
    ∃ e : (s'.pullback p').degree ζ = (s.pullback p).degree ⟨h' ζ.1, hh'.bijOn.mapsTo ζ.2⟩,
      IsTraceLift h' t' ζ.1 _ (e ▸ (s'.pullback p').val ζ)
        ((s.pullback p).val ⟨h' ζ.1, hh'.bijOn.mapsTo ζ.2⟩) := by
  let ζ' : genericPoints Y := ⟨p' ζ.1, mem_genericPoints_of_flat p' ζ.2⟩
  obtain ⟨d, h1⟩ := hs ζ'
  have hx : p (h' ζ.1) = h (p' ζ.1) := by
    rw [← Scheme.Hom.comp_apply, ← sq.w, Scheme.Hom.comp_apply]
  obtain ⟨d₂, h2⟩ := s.exists_specializationMap_val
    (η := ⟨p (h' ζ.1), mem_genericPoints_of_flat p (hh'.bijOn.mapsTo ζ.2)⟩)
    (η' := ⟨h ζ'.1, hh.bijOn.mapsTo ζ'.2⟩) (Subtype.ext hx) (specializes_of_eq hx)
  have key (n : ℤ) (d : s'.degree ζ' = n) (b) (hb : IsTraceLift h' t' ζ.1 n
      (pullbackStalkMap p' _ ζ.1 n (d ▸ s'.val ζ')) (pullbackStalkMap p ω (h' ζ.1) n b))
      (m : ℤ) (d₂ : n = m) : IsTraceLift h' t' ζ.1 m (d.trans d₂ ▸ (s'.pullback p').val ζ)
        (pullbackStalkMap p ω (h' ζ.1) m (d₂ ▸ b)) := by
    subst d d₂
    exact hb
  exact ⟨d.trans d₂, (congrArg (fun b ↦ IsTraceLift h' t' ζ.1 _ _
    (pullbackStalkMap p ω (h' ζ.1) _ b)) h2).mp
      (key _ d _ (h1.baseChange sq ht (specializes_of_eq hx)) _ d₂)⟩

variable [IsNormal W] [IsNormal W'] [IsNormal Y] [IsNormal Y']

/-- The canonical divisor associated with the base change `h'` of `h` along a flat morphism `p`, the
dualizing complex $\mathbf{L}p^*\omega$ and the pullback of `s` is the one associated with
$\mathbf{L}(p')^*h^!\omega$ and the pullback of the rational section $s_Y$. -/
theorem canonicalDivisor_pullback [Flat p] [Flat p'] [IsProper h] [IsProper h']
    (sq : IsPullback p' h' h p) (hh : IsBirational h) (hh' : IsBirational h')
    (hω : IsDualizingComplex ω.obj) (hω' : IsDualizingComplex ((pullbackQCoh p).obj ω).obj)
    (s : RationalSection ω.obj) :
    canonicalDivisor h' hh' hω' (s.pullback p) = ((s.properShriek h hh hω).pullback p').divisor
      (isDualizingComplex_pullbackQCoh_properShriek sq hω hω') := by
  obtain ⟨α, hα⟩ := exists_iso_pullbackQCoh_map_qcqsTrace sq ω
    (isBoundedBelow_of_isDualizingComplex _ hω)
  exact (canonicalDivisor_eq_of_iso h' hh' hω' (s.pullback p) _ α rfl _ _
    (exists_isTraceLift_pullback sq hh hh' hα
      (existsUnique_rationalSection_properShriek h hh hω s).choose_spec.1)).symm

omit [IsNoetherian W'] [IsNoetherian Y'] [IsNormal W'] [IsNormal Y'] in
/-- **Lemma 9.10 (2)** (`lem:vanishing-same-section`), the restriction to an open subscheme.

Source statement: "Let $W_1 \subseteq W$ be an open subscheme.  Denote by $h_1\colon Y \times_W W_1
\to W_1$ the restriction of $h$.  The restriction of $s$ consists of its components at the generic
points in $W_1$.  Then $K_Y|_{Y \times_W W_1}$ is the canonical divisor associated with $h_1$, the
dualizing complex $\omega^\bullet_W|_{W_1}$, and the restriction of $s$."

The restriction of `s` is its pullback along the inclusion of $W_1$, and the equality of divisors is
the one of the coefficients at every point.  The restriction of $\omega$ is dualizing by
`DCAG.Duality.isDualizingComplex_pullbackQCoh_of_isOpenImmersion`; the open subschemes are
Noetherian, by `DCAG.Duality.isNoetherian_of_isOpenImmersion`. -/
@[paper Lan26m "lem:vanishing-same-section" "(2)"]
theorem canonicalDivisor_morphismRestrict (h : Y ⟶ W) [IsProper h] (hh : IsBirational h)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    (W₁ : W.Opens) [IsNoetherian W₁.toScheme] [IsNoetherian (h ⁻¹ᵁ W₁).toScheme]
    (y : (h ⁻¹ᵁ W₁).toScheme) :
    canonicalDivisor (h ∣_ W₁) (hh.morphismRestrict W₁)
      (isDualizingComplex_pullbackQCoh_of_isOpenImmersion W₁.ι hω) (s.pullback W₁.ι) y =
      canonicalDivisor h hh hω s y.1 := by
  have sq := (isPullback_morphismRestrict h W₁).flip
  rw [canonicalDivisor_pullback sq hh (hh.morphismRestrict W₁) hω _ s]
  exact RationalSection.divisor_pullback_apply _ (isDualizingComplex_properShriek h ω hω) _ _ y

end AlgebraicGeometry
