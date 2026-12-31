/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
import SchemeTheory.LimitsOfSchemes.EventualMapEq
import SchemeTheory.LimitsOfSchemes.ExtendScalarsCancel
public import SchemeTheory.Divisors.DivisorSheaf.Defs
public import SchemeTheory.Divisors.RatCartier.Pullback.Defs
public import SchemeTheory.MorphismsOfSchemes.Birational.StrictTransform.Basic
import SchemeTheory.Divisors.DivisorSheaf.Basic
import SchemeTheory.Divisors.RatCartier.Basic
import SchemeTheory.LimitsOfSchemes.HomGlue

/-!
# Direct images of rounded-up divisors

Let $h \colon Y \to W$ be a proper birational morphism of normal Noetherian schemes, `N` a
`ℚ`-Cartier Weil divisor on `W` and `A` a `ℚ`-divisor on `Y` whose coefficients are larger than
$-1$, and at most zero at the strict transforms.  Then
$h_*\mathcal{O}_Y(\lceil h^*N + A \rceil) = \mathcal{O}_W(N)$.

## Main results

* `AlgebraicGeometry.IsBirational.bijective_genericPullback`: a birational morphism identifies the
  rational functions.
* `AlgebraicGeometry.isDivisorSection_roundUp_iff`: the sections.
* `AlgebraicGeometry.existsUnique_divisorSheaf_iso_pushforward_roundUp`: the sheaves.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.23.
-/

public section

open CategoryTheory TopologicalSpace Order Opposite

universe u

namespace AlgebraicGeometry

variable {W Y : Scheme.{u}}

/-- A birational morphism identifies the rational functions of its source and target. -/
theorem IsBirational.bijective_genericPullback {h : Y ⟶ W} (hh : IsBirational h) :
    Function.Bijective (h.genericPullback hh.isMaximallyDominating) := by
  have hb (η : genericPoints Y) : Function.Bijective (h.stalkMap η.1) :=
    have := hh.isIso_stalkMap η.1 η.2
    ConcreteCategory.bijective_of_isIso (h.stalkMap η.1)
  refine ⟨fun f g hfg ↦ funext fun ξ ↦ ?_, fun f ↦ ?_⟩
  · obtain ⟨η, hη, hξ⟩ := hh.bijOn.surjOn ξ.2
    obtain rfl : ⟨h η, hh.bijOn.mapsTo hη⟩ = ξ := Subtype.ext hξ
    exact (hb ⟨η, hη⟩).1 (congrFun hfg ⟨η, hη⟩)
  · have key (ξ : genericPoints W) : ∃ c : W.presheaf.stalk ξ.1, ∀ g : W.GenericFunctions, g ξ = c →
        ∀ η : genericPoints Y, ⟨h η.1, hh.bijOn.mapsTo η.2⟩ = ξ →
          h.genericPullback hh.isMaximallyDominating g η = f η := by
      obtain ⟨η, hη, hξ⟩ := hh.bijOn.surjOn ξ.2
      obtain rfl : ⟨h η, hh.bijOn.mapsTo hη⟩ = ξ := Subtype.ext hξ
      obtain ⟨c, hc⟩ := (hb ⟨η, hη⟩).2 (f ⟨η, hη⟩)
      refine ⟨c, fun g hg η' hη' ↦ ?_⟩
      obtain rfl : η' = ⟨η, hη⟩ := Subtype.ext (hh.bijOn.injOn η'.2 hη (congrArg Subtype.val hη'))
      exact (congrArg _ hg).trans hc
    choose g hg using key
    exact ⟨g, funext fun η ↦ hg _ g rfl η rfl⟩

section Orders

variable [IsNormal W] [IsLocallyNoetherian W] [IsNormal Y] [IsLocallyNoetherian Y] (h : Y ⟶ W)
  (hh : IsMaximallyDominating h)

omit [IsLocallyNoetherian Y] [IsNormal Y] in
/-- The generic point of the component of `y` is mapped to that of the component of `h y`. -/
theorem Scheme.Hom.apply_componentGenericPoint (y : Y) :
    (⟨h (Y.componentGenericPoint y), hh.mapsTo (Y.componentGenericPoint y).2⟩ : genericPoints W) =
      W.componentGenericPoint (h y) :=
  Scheme.eq_componentGenericPoint ((Y.componentGenericPoint_specializes y).map h.continuous)

omit [IsNormal Y] [IsLocallyNoetherian Y] in
/-- The pullback of a rational function is zero on the component of `y` if and only if the function
is zero on the component of `h y`. -/
theorem Scheme.Hom.genericPullback_componentGenericPoint_eq_zero_iff (f : W.GenericFunctions)
    (y : Y) : h.genericPullback hh f (Y.componentGenericPoint y) = 0 ↔
      f (W.componentGenericPoint (h y)) = 0 := by
  rw [← h.apply_componentGenericPoint hh y, genericPullback_apply]
  let := (Scheme.isField_stalk_of_mem_genericPoints
    (hh.mapsTo (Y.componentGenericPoint y).2)).toField
  exact map_eq_zero_iff _ (h.stalkMap (Y.componentGenericPoint y).1).hom.injective

/-- The pullback of a rational function which has no poles near `h y` has no pole at `y`. -/
theorem Scheme.orderAt_genericPullback_nonneg {g : W.GenericFunctions} {y : Y}
    (hg : ∀ x : W, coheight x = 1 → x ⤳ h y → 0 ≤ W.orderAt g x) :
    0 ≤ Y.orderAt (h.genericPullback hh g) y := by
  by_cases hy : coheight y = 1
  swap
  · exact (orderAt_of_coheight_ne_one _ hy).ge
  have s := Y.componentGenericPoint_specializes y
  by_cases h0 : h.genericPullback hh g (Y.componentGenericPoint y) = 0
  · exact (orderAt_eq_zero_of_apply_eq_zero h0).ge
  obtain ⟨a, ha⟩ := mem_range_stalkSpecializes_of_forall_orderAt_nonneg
    (η := ⟨_, hh.mapsTo (Y.componentGenericPoint y).2⟩) (s.map h.continuous) hg
  refine (orderAt_nonneg_iff hy s h0).2 ⟨h.stalkMap y a, ?_⟩
  rw [Hom.genericPullback_apply, ← ha]
  exact (h.stalkSpecializes_stalkMap_apply _ y s a).symm

/-- **A section of `O_W(N)` has poles bounded by `h^*N` after pullback.** -/
theorem orderAt_genericPullback_add_ratCartierPullback_nonneg {N : AlgebraicCycle W ℤ}
    (hN : IsRatCartier N.toRat) {U : W.Opens} {f : W.GenericFunctions} (hf : IsDivisorSection N U f)
    {y : Y} (hy : h y ∈ U) (h0 : f (W.componentGenericPoint (h y)) ≠ 0) :
    0 ≤ Y.orderAt (h.genericPullback hh f) y + ratCartierPullback h hh hN y := by
  obtain ⟨n, hn, hloc⟩ := id hN
  obtain ⟨V, ψ, hV, hψ⟩ := hloc (h y)
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hfn : (f ^ n) (W.componentGenericPoint (h y)) ≠ 0 := pow_ne_zero n h0
  have key : 0 ≤ Y.orderAt (h.genericPullback hh (f ^ n * ψ)) y := by
    refine Scheme.orderAt_genericPullback_nonneg h hh fun x hx s ↦ ?_
    have e : W.componentGenericPoint (h y) = W.componentGenericPoint x :=
      (Scheme.eq_componentGenericPoint ((W.componentGenericPoint_specializes x).trans s)).symm
    rw [Scheme.orderAt_mul (e ▸ hfn) (hψ.ne_zero _), Scheme.orderAt_pow (e ▸ h0)]
    have h₁ := hf x (s.mem_open U.isOpen hy) hx (e ▸ h0)
    have h₂ := hψ.mul_apply_eq x (s.mem_open V.isOpen hV)
    rw [AlgebraicCycle.toRat_apply] at h₂
    have h₃ : n * N x = W.orderAt ψ x := by exact_mod_cast h₂
    rw [← h₃, ← mul_add]
    positivity
  have h0' : h.genericPullback hh f (Y.componentGenericPoint y) ≠ 0 :=
    fun e ↦ h0 ((h.genericPullback_componentGenericPoint_eq_zero_iff hh f y).1 e)
  have h₄ := (isLocalEquation_ratCartierPullback h hh hN hψ).mul_apply_eq y hV
  rw [map_mul, map_pow, Scheme.orderAt_mul (pow_ne_zero n h0')
    (h.genericPullback_ne_zero hh hψ.ne_zero _), Scheme.orderAt_pow h0'] at key
  refine (mul_nonneg_iff_of_pos_left hn').1 ?_
  rw [mul_add, h₄]
  exact_mod_cast key

end Orders

section RoundUp

variable [IsNoetherian W] [IsNormal W] [IsNoetherian Y] [IsNormal Y] (h : Y ⟶ W) [IsProper h]
  (hh : IsBirational h) {N : AlgebraicCycle W ℤ} (hN : IsRatCartier N.toRat)
  {A : AlgebraicCycle Y ℚ} (hA : ∀ y : Y, coheight y = 1 → -1 < A y)
  (hA' : ∀ (w : W) (hw : coheight w = 1), A (strictTransform h hh hw) ≤ 0)

include hA hA' in
/-- **Lemma 9.23** (`lem:vanishing-round-up`), the sections: a rational function `f` on `W` is a
section of $\mathcal{O}_W(N)$ over `U` if and only if $h^*f$ is a section of
$\mathcal{O}_Y(\lceil h^*N + A \rceil)$ over $h^{-1}(U)$.

Source statement: "Let $h\colon Y \to W$ be a proper birational morphism of normal Noetherian
schemes.  Pick a $\mathbb{Q}$-Cartier Weil divisor $N$ on $W$ and a $\mathbb{Q}$-divisor $A$ on $Y$
whose coefficients are all $> -1$.  Suppose that the coefficients of $A$ at the strict transforms of
the prime divisors of $W$ are $\leq 0$.  Then
$h_\ast\mathcal{O}_Y(\lceil h^\ast N + A \rceil) = \mathcal{O}_W(N)$ as subsheaves of the constant
sheaf of rational functions."

This is the equality of the subsheaves; the isomorphism of the sheaves of modules is
`AlgebraicGeometry.existsUnique_divisorSheaf_iso_pushforward_roundUp`. -/
@[paper Lan26m "lem:vanishing-round-up" "(sections)"]
theorem isDivisorSection_roundUp_iff (U : W.Opens) (f : W.GenericFunctions) :
    IsDivisorSection (ratCartierPullback h hh.isMaximallyDominating hN + A).roundUp (h ⁻¹ᵁ U)
      (h.genericPullback hh.isMaximallyDominating f) ↔ IsDivisorSection N U f := by
  constructor
  · intro hf w hw h1 h0
    have hy := apply_strictTransform h hh h1
    have := isIso_stalkMap_strictTransform h hh h1
    have h₁ := hf (strictTransform h hh h1) (show h _ ∈ U from hy.symm ▸ hw)
      (coheight_strictTransform h hh h1)
      fun e ↦ h0 (hy ▸ (h.genericPullback_componentGenericPoint_eq_zero_iff _ f _).1 e)
    have h₂ : ⌈(N w : ℚ) + A (strictTransform h hh h1)⌉ = N w := by
      rw [Int.ceil_eq_iff]
      constructor
      · linarith [hA _ (coheight_strictTransform h hh h1)]
      · linarith [hA' w h1]
    rw [Scheme.orderAt_genericPullback, hy, AlgebraicCycle.roundUp_apply] at h₁
    have h₃ : (ratCartierPullback h hh.isMaximallyDominating hN + A) (strictTransform h hh h1) =
        (N w : ℚ) + A (strictTransform h hh h1) :=
      congrArg (· + A (strictTransform h hh h1)) (ratCartierPullback_strictTransform h hh hN h1)
    rwa [h₃, h₂] at h₁
  · intro hf y hy h1 h0
    have h₁ := orderAt_genericPullback_add_ratCartierPullback_nonneg h hh.isMaximallyDominating hN
      hf hy fun e ↦ h0 ((h.genericPullback_componentGenericPoint_eq_zero_iff _ f y).2 e)
    have h₂ := hA y h1
    rw [AlgebraicCycle.roundUp_apply, ← neg_le_iff_add_nonneg', Int.le_ceil_iff]
    change _ < ratCartierPullback h hh.isMaximallyDominating hN y + A y
    push_cast
    linarith

include hA hA' in
/-- The pullback of a section of $\mathcal{O}_W(N)$ over `U` is given by exactly one section of
$\mathcal{O}_Y(\lceil h^*N + A \rceil)$ over $h^{-1}(U)$. -/
theorem existsUnique_divisorSheafValues_eq_genericPullback (U : W.Opens)
    (s : Γ(divisorSheaf N, U)) :
    ∃! t : Γ(divisorSheaf (ratCartierPullback h hh.isMaximallyDominating hN + A).roundUp, h ⁻¹ᵁ U),
      divisorSheafValues _ (h ⁻¹ᵁ U) t =
        h.genericPullback hh.isMaximallyDominating (divisorSheafValues N U s) := by
  obtain ⟨t, ht⟩ := exists_divisorSheafValues_eq
    ((isDivisorSection_roundUp_iff h hh hN hA hA' U _).2 (isDivisorSection_divisorSheafValues s))
  refine ⟨t, funext fun η ↦ ?_, fun t' ht' ↦ divisorSheaf_section_ext fun η hη ↦
    (congrFun ht' η).trans (ht η hη).symm⟩
  by_cases hη : η.1 ∈ h ⁻¹ᵁ U
  · exact ht η hη
  · rw [divisorSheafValues_apply_of_notMem t hη, Scheme.Hom.genericPullback_apply,
      divisorSheafValues_apply_of_notMem s (η := ⟨h η.1, hh.bijOn.mapsTo η.2⟩) hη, map_zero]

include hA hA' in
/-- A morphism $\mathcal{O}_W(N) \to h_*\mathcal{O}_Y(\lceil h^*N + A \rceil)$ which is the pullback
of rational functions on the sections is an isomorphism. -/
private theorem isIso_of_divisorSheafValues_eq_genericPullback
    (φ : divisorSheaf N ⟶ (Scheme.Modules.pushforward h).obj
      (divisorSheaf (ratCartierPullback h hh.isMaximallyDominating hN + A).roundUp))
    (hφ : ∀ (U : W.Opens) (s : Γ(divisorSheaf N, U)), divisorSheafValues _ (h ⁻¹ᵁ U) (φ.app U s) =
      h.genericPullback hh.isMaximallyDominating (divisorSheafValues N U s)) : IsIso φ := by
  refine Scheme.Modules.Hom.isIso_iff_isIso_app.2 fun U ↦ ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun s t hst ↦ divisorSheaf_section_ext fun η _ ↦ congrFun
    (hh.bijective_genericPullback.1 ?_) η, fun t ↦ ?_⟩
  · exact (hφ U s).symm.trans ((congrArg (divisorSheafValues _ (h ⁻¹ᵁ U)) hst).trans (hφ U t))
  · obtain ⟨f, hf⟩ := hh.bijective_genericPullback.2 (divisorSheafValues _ (h ⁻¹ᵁ U) t)
    obtain ⟨s, hs⟩ := exists_divisorSheafValues_eq ((isDivisorSection_roundUp_iff h hh hN hA hA' U
      f).1 (hf ▸ isDivisorSection_divisorSheafValues t))
    refine ⟨s, divisorSheaf_section_ext fun η hη ↦ (congrFun (hφ U s) η).trans ?_⟩
    rw [← hf, Scheme.Hom.genericPullback_apply, hs ⟨h η.1, hh.bijOn.mapsTo η.2⟩ hη,
      Scheme.Hom.genericPullback_apply]

include hA hA' in
/-- **Lemma 9.23** (`lem:vanishing-round-up`), the sheaves: there is exactly one isomorphism
$\mathcal{O}_W(N) \cong h_*\mathcal{O}_Y(\lceil h^*N + A \rceil)$ which is the pullback of rational
functions on the sections.

Source statement: "Then $h_\ast\mathcal{O}_Y(\lceil h^\ast N + A \rceil) = \mathcal{O}_W(N)$ as
subsheaves of the constant sheaf of rational functions." -/
@[paper Lan26m "lem:vanishing-round-up"]
theorem existsUnique_divisorSheaf_iso_pushforward_roundUp :
    ∃! e : divisorSheaf N ≅ (Scheme.Modules.pushforward h).obj
        (divisorSheaf (ratCartierPullback h hh.isMaximallyDominating hN + A).roundUp),
      ∀ (U : W.Opens) (s : Γ(divisorSheaf N, U)),
        divisorSheafValues _ (h ⁻¹ᵁ U) (e.hom.app U s) =
          h.genericPullback hh.isMaximallyDominating (divisorSheafValues N U s) := by
  let E := (ratCartierPullback h hh.isMaximallyDominating hN + A).roundUp
  have key := existsUnique_divisorSheafValues_eq_genericPullback h hh hN hA hA'
  choose g hg hg' using key
  replace hg (U : W.Opens) (s : Γ(divisorSheaf N, U)) : divisorSheafValues E (h ⁻¹ᵁ U) (g U s) =
    h.genericPullback hh.isMaximallyDominating (divisorSheafValues N U s) := hg U s
  let φ : divisorSheaf N ⟶ (Scheme.Modules.pushforward h).obj (divisorSheaf E) :=
    DCAG.AlgebraicGeometry.ModuleLimits.homOfSections g
      (fun U s t ↦ divisorSheaf_section_ext fun η _ ↦ by
        rw [hg, map_add, map_add, ← hg, ← hg]
        exact (congrFun (map_add (divisorSheafValues E (h ⁻¹ᵁ U)) (g U s) (g U t)) η).symm)
      (fun U r s ↦ divisorSheaf_section_ext fun η hη ↦ by
        refine Eq.trans ?_ (divisorSheafValues_smul (h.app U r) (g U s) hη).symm
        rw [hg, hg, Scheme.Hom.genericPullback_apply, Scheme.Hom.genericPullback_apply,
          divisorSheafValues_smul r s (η := ⟨h η.1, hh.bijOn.mapsTo η.2⟩) hη, map_mul]
        exact congrArg (· * _) (h.germ_stalkMap_apply U η.1 hη r))
      (fun U V i s ↦ divisorSheaf_section_ext fun η hη ↦ by
        refine Eq.trans ?_ (divisorSheafValues_map (homOfLE (h.preimage_mono i)) (g V s) hη).symm
        rw [hg, hg, Scheme.Hom.genericPullback_apply, Scheme.Hom.genericPullback_apply,
          divisorSheafValues_map (homOfLE i) s (η := ⟨h η.1, hh.bijOn.mapsTo η.2⟩) hη])
  have := isIso_of_divisorSheafValues_eq_genericPullback h hh hN hA hA' φ hg
  refine ⟨asIso φ, hg, fun e he ↦ Iso.ext (Scheme.Modules.hom_ext _ _ fun U ↦ ?_)⟩
  ext s
  exact hg' U s _ (he U s)

end RoundUp

end AlgebraicGeometry
