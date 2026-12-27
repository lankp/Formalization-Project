/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Pullback
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RegularPullback.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.StrictTransform.Defs
public import FourierMukai.Tags.Attribute
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.BaseChange
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.DivisorSheaf.RoundUp
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Transport
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RegularPullback.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.ProperTrace.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.ProperTrace.Dualizing
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.StalkMaps.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.StrictTransform.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.RegularCodimensionOne

/-!
# Canonical divisors and regular base change

Let `p` be a regular morphism of normal Noetherian schemes and $\omega$ a dualizing complex on the
target whose pullback is a dualizing complex.  The canonical divisor of the pullback of a rational
section is the pullback of its canonical divisor, on the schemes themselves and on proper birational
models.

## Main results

* `AlgebraicGeometry.RationalSection.divisor_pullback`
* `AlgebraicGeometry.canonicalDivisor_pullback_eq_regularPullback`

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.31.
-/

public section

open CategoryTheory CategoryTheory.Limits Order
open Stacks.Duality Stacks.ModuleSkyscraper
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W W' : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W] [IsNormal W']
  [IsLocallyNoetherian W'] {p : W' ⟶ W}

/-- Orders are unchanged by a regular morphism at a point of codimension one over a point of
codimension one, for a rational function which is nonzero on the component of the point. -/
theorem Scheme.Hom.IsRegular.orderAt_genericPullback_of_ne_zero (hp : p.IsRegular)
    (hh : IsMaximallyDominating p) {f : W.GenericFunctions} {x : W'}
    (hx : coheight x = 1) (hx' : coheight (p x) = 1)
    (hf : f ⟨p (W'.componentGenericPoint x), hh.mapsTo (W'.componentGenericPoint x).2⟩ ≠ 0) :
    W'.orderAt (p.genericPullback hh f) x = W.orderAt f (p x) := by
  classical
  let g : W.GenericFunctions := fun ξ ↦ if f ξ = 0 then 1 else f ξ
  have hg : IsUnit g := isUnit_iff_forall_ne_zero.2 fun ξ ↦ by
    by_cases h : f ξ = 0
    · have : Nontrivial (W.presheaf.stalk ξ.1) := inferInstance
      simp [g, h]
    · simp [g, h]
  have he : g ⟨p (W'.componentGenericPoint x), hh.mapsTo (W'.componentGenericPoint x).2⟩ = f _ :=
    ite_eq_right hf
  have h := hp.orderAt_genericPullback hh hg.unit hx hx'
  rw [hg.unit_spec] at h
  rw [orderAt_congr (g := p.genericPullback hh g) (by
    rw [Hom.genericPullback_apply, Hom.genericPullback_apply, he]), h]
  refine orderAt_congr ?_
  have hη := eq_componentGenericPoint (η := ⟨_, hh.mapsTo (W'.componentGenericPoint x).2⟩)
    ((W'.componentGenericPoint_specializes x).map p.continuous)
  exact hη ▸ he

variable {ω : quasiCoherentDerivedCategory W}

omit [IsLocallyNoetherian W] in
/-- **Generators pull back to generators**: if `s` is `f g` for a generator `g` of the stalk of
$H^m(\omega)$ at `p x`, then the coefficient at `x` of the canonical divisor of the pullback of `s`
is the order of the pullback of `f`. -/
theorem RationalSection.divisor_pullback_apply_eq_orderAt [Flat p]
    (hω' : IsDualizingComplex ((pullbackQCoh p).obj ω).obj) (s : RationalSection ω.obj) {x : W'}
    (hx : coheight x = 1) {ζ : genericPoints W'} (hζ : ζ.1 ⤳ x) {m : ℤ}
    (d : m = s.degree ⟨p ζ.1, mem_genericPoints_of_flat p ζ.2⟩)
    {g : (modulesStalkFunctor W (p x)).obj (cohomologySheaf ω.obj m)}
    (hg : Submodule.span (W.presheaf.stalk (p x)) {g} = ⊤) {f : W.GenericFunctions}
    (hf : f ⟨p ζ.1, mem_genericPoints_of_flat p ζ.2⟩ ≠ 0)
    (hs : s.val ⟨p ζ.1, mem_genericPoints_of_flat p ζ.2⟩ =
      f ⟨p ζ.1, mem_genericPoints_of_flat p ζ.2⟩ •
        d ▸ specializationMap _ (hζ.map p.continuous) g) :
    (s.pullback p).divisor hω' x =
      W'.orderAt (p.genericPullback (isMaximallyDominating_of_flat p) f) x := by
  subst d
  refine (s.pullback p).divisor_apply_eq_orderAt hω' hx hζ rfl
    (span_pullbackStalkMap_eq_top p (Flat.stalkMap p x) hg) ?_ ?_
  · let : Field (W.presheaf.stalk (p ζ.1)) :=
      (isField_stalk_of_mem_genericPoints (mem_genericPoints_of_flat p ζ.2)).toField
    exact (hf.isUnit.map (p.stalkMap ζ.1).hom).ne_zero
  · exact (congrArg (pullbackStalkMap p ω ζ.1 _) hs).trans ((pullbackStalkMap_smul p _ _).trans
      (congrArg _ (specializationMap_pullbackStalkMap p hζ g).symm))

/-- The canonical divisor of the pullback of a rational section along a flat morphism has
coefficient zero at a point of codimension one over a generic point, since the section generates the
stalk there. -/
theorem RationalSection.divisor_pullback_apply_eq_zero [Flat p] (hω : IsDualizingComplex ω.obj)
    (hω' : IsDualizingComplex ((pullbackQCoh p).obj ω).obj) (s : RationalSection ω.obj) {x : W'}
    (hx : coheight x = 1) (hx' : coheight (p x) = 0) : (s.pullback p).divisor hω' x = 0 := by
  have hξ : p x ∈ genericPoints W := mem_genericPoints_iff_coheight_eq_zero.2 hx'
  have hζ := W'.componentGenericPoint_specializes x
  let η : genericPoints W := ⟨_, mem_genericPoints_of_flat p (W'.componentGenericPoint x).2⟩
  have h : η.1 ⤳ p x := hζ.map p.continuous
  have he : η = ⟨p x, hξ⟩ :=
    (eq_componentGenericPoint h).trans (eq_componentGenericPoint (specializes_rfl (x := p x))).symm
  obtain ⟨d, hd⟩ := s.exists_specializationMap_val he h
  rw [s.divisor_pullback_apply_eq_orderAt hω' hx hζ d (s.span_val_eq_top hω ⟨p x, hξ⟩)
    (f := 1) ?_ ?_, map_one, orderAt_one]
  · exact one_ne_zero (α := W.presheaf.stalk η.1)
  · exact hd.symm.trans (one_smul (W.presheaf.stalk η.1) _).symm

/-- **Lemma 9.31 (1)** (`lem:vanishing-canonical-base-change-base`), the canonical divisor.

Source statement: "Let $W$ be a normal excellent Noetherian scheme over $\mathbb{Q}$ with a
dualizing complex $\omega^\bullet_W$.  Consider a regular morphism $p\colon W^\prime \to W$ with
$W^\prime$ Noetherian and excellent.  Suppose that $\mathbf{L}p^\ast\omega^\bullet_W$ is a dualizing
complex on $W^\prime$.  [...]  Moreover, the canonical divisor $K_{W^\prime}$ associated with
$\mathbf{L}p^\ast\omega^\bullet_W$ and the pullback of the rational sections defining $K_W$ is
$p^\ast K_W$."

The schemes only have to be locally Noetherian.  That $W^\prime$ is normal is
`AlgebraicGeometry.Scheme.Hom.IsRegular.isNormal_source`, and that `p` is flat is
`AlgebraicGeometry.Scheme.Hom.IsRegular.flat`. -/
@[paper Lan26m "lem:vanishing-canonical-base-change-base" "(canonical divisor)"]
theorem RationalSection.divisor_pullback [Flat p] (hp : p.IsRegular)
    (hω : IsDualizingComplex ω.obj) (hω' : IsDualizingComplex ((pullbackQCoh p).obj ω).obj)
    (s : RationalSection ω.obj) :
    (s.pullback p).divisor hω' = (s.divisor hω).regularPullback hp := by
  classical
  ext x
  rw [AlgebraicCycle.regularPullback_apply]
  by_cases hx : coheight x = 1
  swap
  · rw [ite_eq_right fun h ↦ hx h.1]
    exact not_not.1 fun h ↦ hx ((s.pullback p).isWeilDivisor_divisor hω' h)
  have hh := isMaximallyDominating_of_flat p
  have hζ := W'.componentGenericPoint_specializes x
  let η : genericPoints W := ⟨_, hh.mapsTo (W'.componentGenericPoint x).2⟩
  obtain ⟨hx', -⟩ | hx' := hp.coheight_eq_one_or_eq_zero hx
  · obtain ⟨g, f, hg, hf, hs, hn⟩ :=
      s.exists_eq_smul_specializationMap hω hx' (η := η) (hζ.map p.continuous)
    rw [ite_eq_left ⟨hx, hx'⟩, ← hn, ← hp.orderAt_genericPullback_of_ne_zero hh hx hx' hf]
    exact s.divisor_pullback_apply_eq_orderAt hω' hx hζ rfl hg hf hs
  · rw [ite_eq_right fun h ↦ by simp [hx'] at h]
    exact s.divisor_pullback_apply_eq_zero hω hω' hx hx'

variable {Y Y' : Scheme.{u}} [IsNoetherian W] [IsNoetherian W'] [IsNoetherian Y] [IsNoetherian Y']
  [IsNormal Y] [IsNormal Y'] {p' : Y' ⟶ Y} {h' : Y' ⟶ W'} {h : Y ⟶ W}

/-- The pullback of $K_Y$ to the base change `Y'` has at the strict transform of a prime divisor
`P'` of `W'` the coefficient of the pullback of $K_W$ at `P'`: the image $\xi$ of the generic point
of `P'` in `W` has codimension at most one, and there is exactly one point of `Y` over it. -/
theorem regularPullback_canonicalDivisor_strictTransform [IsProper h] [IsProper h']
    (hp : p.IsRegular) (hp' : p'.IsRegular) (sq : IsPullback p' h' h p) (hh : IsBirational h)
    (hh' : IsBirational h') (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) {w' : W'}
    (hw' : coheight w' = 1) :
    (canonicalDivisor h hh hω s).regularPullback hp' (strictTransform h' hh' hw') =
      (s.divisor hω).regularPullback hp w' := by
  classical
  have hy : h (p' (strictTransform h' hh' hw')) = p w' := by
    rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply, apply_strictTransform]
  rw [AlgebraicCycle.regularPullback_apply, AlgebraicCycle.regularPullback_apply]
  obtain ⟨hξ, -⟩ | hξ := hp.coheight_eq_one_or_eq_zero hw'
  · rw [eq_strictTransform h hh hξ hy, canonicalDivisor_strictTransform]
    simp [hw', hξ]
  · have hU : h (p' (strictTransform h' hh' hw')) ∈ h.isoOpen :=
      hy ▸ mem_isoOpen_of_coheight_le_one h hh (hξ.trans_le zero_le_one)
    have h0 := (coheight_apply_of_isIso_restrict h h.isoOpen hU).symm.trans (hy ▸ hξ)
    simp [hξ, h0]

/-- The divisor of the pullback of a rational function which has order zero along every prime
divisor is zero, since the function is a unit. -/
theorem principalCycle_genericPullback_eq_zero {X Z : Scheme.{u}} [IsNormal X]
    [IsLocallyNoetherian X] [IsNormal Z] [IsLocallyNoetherian Z] (g : Z ⟶ X)
    (hg : IsMaximallyDominating g) {f : X.GenericFunctions} (hf : ∀ η, f η ≠ 0)
    (h0 : ∀ x : X, coheight x = 1 → X.orderAt f x = 0) :
    principalCycle (g.genericPullback hg f) = 0 := by
  have h1 (η : genericPoints X) : (1 : X.GenericFunctions) η ≠ 0 := by
    have : Nontrivial (X.presheaf.stalk η.1) := inferInstance
    exact one_ne_zero (α := X.presheaf.stalk η.1)
  ext z
  have h := orderAt_genericPullback_mono g hg hf h1 z fun x hx _ ↦ by rw [h0 x hx, orderAt_one]
  have h' := orderAt_genericPullback_mono g hg h1 hf z fun x hx _ ↦ by rw [h0 x hx, orderAt_one]
  rw [map_one, orderAt_one] at h h'
  exact le_antisymm h h'

/-- **Lemma 9.31 (2)** (`lem:vanishing-canonical-base-change-model`), the canonical divisor.

Source statement: "Let $h\colon Y \to W$ be a proper birational morphism with $Y$ regular.  Denote
by $p^\prime\colon Y \times_W W^\prime \to Y$ and
$h^\prime\colon Y \times_W W^\prime \to W^\prime$ the projections.  [...]  Moreover, the canonical
divisor $K_{Y \times_W W^\prime}$ defined through $h^\prime$ by $\mathbf{L}p^\ast\omega^\bullet_W$
and the rational sections defining $K_{W^\prime}$ is $(p^\prime)^\ast K_Y$."

The fibre product is given by a cartesian square, and `Y` only has to be normal: a regular scheme is
normal by AxiomMath's `AlgebraicGeometry.isNormal_of_isRegular`.  Then $Y \times_W W^\prime$ is
normal by `AlgebraicGeometry.Scheme.Hom.IsRegular.isNormal_source`, and $h^\prime$ is proper and
birational by `AlgebraicGeometry.IsBirational.of_isPullback_of_flat`.  The schemes need not be
affine for the isomorphism $\mathbf{L}(p^\prime)^\ast h^!\omega^\bullet_W \cong
(h^\prime)^!\mathbf{L}p^\ast\omega^\bullet_W$, which is
`AlgebraicGeometry.exists_iso_pullbackQCoh_map_qcqsTrace`. -/
@[paper Lan26m "lem:vanishing-canonical-base-change-model" "(canonical divisor)"]
theorem canonicalDivisor_pullback_eq_regularPullback [Flat p] [IsProper h] [IsProper h']
    (hp : p.IsRegular) (sq : IsPullback p' h' h p) (hh : IsBirational h) (hh' : IsBirational h')
    (hω : IsDualizingComplex ω.obj) (hω' : IsDualizingComplex ((pullbackQCoh p).obj ω).obj)
    (s : RationalSection ω.obj) :
    canonicalDivisor h' hh' hω' (s.pullback p) =
      (canonicalDivisor h hh hω s).regularPullback (hp.of_isPullback sq.flip) := by
  have hp' := hp.of_isPullback sq.flip
  have := hp'.flat
  have hY := isDualizingComplex_properShriek h ω hω
  have hY' := isDualizingComplex_pullbackQCoh_properShriek sq hω hω'
  have hS := isDualizingComplex_properShriek h' _ hω'
  obtain ⟨α, -⟩ := exists_iso_pullbackQCoh_map_qcqsTrace sq ω
    (isBoundedBelow_of_isDualizingComplex _ hω)
  -- the two rational sections of the same dualizing complex differ by a rational function on `W'`
  obtain ⟨g, hg, e⟩ := RationalSection.exists_eq_smul hS ((s.pullback p).properShriek h' hh' hω')
    (((s.properShriek h hh hω).pullback p').map ((ObjectProperty.ι _).mapIso α))
  obtain ⟨f, rfl⟩ := hh'.bijective_genericPullback.2 g
  have key : (canonicalDivisor h hh hω s).regularPullback hp' =
      principalCycle (h'.genericPullback hh'.isMaximallyDominating f) +
        canonicalDivisor h' hh' hω' (s.pullback p) := by
    refine ((s.properShriek h hh hω).divisor_pullback hp' hY hY').symm.trans ?_
    rw [← RationalSection.divisor_map hY' hS ((ObjectProperty.ι _).mapIso α), e]
    exact RationalSection.divisor_smul hS _ hg _
  have hf := isUnit_iff_forall_ne_zero.1 ((isUnit_map_iff (RingEquiv.ofBijective _
    hh'.bijective_genericPullback) f).1 (isUnit_iff_forall_ne_zero.2 hg))
  rw [key, principalCycle_genericPullback_eq_zero h' _ hf fun w' hw' ↦ ?_, zero_add]
  -- the coefficients at the strict transform of a prime divisor of `W'`
  have hc := DFunLike.congr_fun key (strictTransform h' hh' hw')
  have := isIso_stalkMap_strictTransform h' hh' hw'
  rw [regularPullback_canonicalDivisor_strictTransform hp hp' sq hh hh' hω s hw',
    ← s.divisor_pullback hp hω hω'] at hc
  replace hc := hc.trans (congrArg₂ (· + ·) (orderAt_genericPullback h' _ f _)
    (canonicalDivisor_strictTransform h' hh' hω' _ hw'))
  rw [apply_strictTransform] at hc
  exact add_eq_right.1 hc.symm

end AlgebraicGeometry
