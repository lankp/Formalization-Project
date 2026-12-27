/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.LocalEquation
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Pullback
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Shift
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.BaseChange
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.Choices
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Pullback
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.ProperTrace.DualizingOpenImmersion
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.ProperTrace.DualizingUniqueness

/-!
# Canonical divisors for two dualizing complexes

Let $\omega$ and $\omega'$ be dualizing complexes on a normal Noetherian scheme `W` with rational
sections `s` and `s'`.  Locally on `W`, the canonical divisors $K_W$ and $K_Y$ which they define
differ by $\operatorname{div}(f)$ and $\operatorname{div}(h^*f)$ for a rational function `f`.

## Main results

* `AlgebraicGeometry.exists_mem_divisor_eq_orderAt_add`.
* `AlgebraicGeometry.isLocallyPrincipal_divisor_sub_divisor`: the two canonical divisors differ by a
  Cartier divisor.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.10 (3).
-/

public section

open CategoryTheory
open Stacks.Duality AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W Y : Scheme.{u}}

/-- An open subscheme of a Noetherian scheme is Noetherian. -/
theorem isNoetherian_opens {W : Scheme.{u}} [IsNoetherian W] (V : W.Opens) :
    IsNoetherian V.toScheme where
  isCompact_univ := isCompact_iff_isCompact_univ.1
    (TopologicalSpace.NoetherianSpace.isCompact (V : Set W))

/-- The restriction of $h^*f$ to $h^{-1}(V)$ is the pullback of $f|_V$. -/
private theorem genericPullback_morphismRestrict (h : Y ⟶ W) (hh : IsBirational h) (V : W.Opens)
    (f : W.GenericFunctions) : (h ∣_ V).genericPullback (hh.restrict V).isMaximallyDominating
      (V.ι.genericPullback (isMaximallyDominating_of_flat V.ι) f) =
    (h ⁻¹ᵁ V).ι.genericPullback (isMaximallyDominating_of_flat (h ⁻¹ᵁ V).ι)
      (h.genericPullback hh.isMaximallyDominating f) := by
  have h5 := (isMaximallyDominating_of_flat (h ⁻¹ᵁ V).ι).comp hh.isMaximallyDominating
  exact (((h ∣_ V).genericPullback_comp V.ι _ _
    (morphismRestrict_ι h V ▸ h5 : IsMaximallyDominating (h ∣_ V ≫ V.ι)) f).symm.trans
    (Scheme.Hom.genericPullback_congr (morphismRestrict_ι h V) _ h5 f)).trans
    ((h ⁻¹ᵁ V).ι.genericPullback_comp h _ _ h5 f)

variable [IsNoetherian W] [IsNormal W] {ω ω' : quasiCoherentDerivedCategory W}

/-- Every point has an open neighbourhood `V` with an isomorphism $\varphi \colon \omega'|_V \to
\omega|_V[n]$ and a rational function `f` such that $\varphi(s'|_V) = f s|_V$. -/
theorem exists_mem_pullback_eq_smul (hω : IsDualizingComplex ω.obj)
    (hω' : IsDualizingComplex ω'.obj) (s : RationalSection ω.obj)
    (s' : RationalSection ω'.obj) (x : W) :
    ∃ V : W.Opens, x ∈ V ∧ ∃ (n : ℤ)
      (φ : (pullbackQCoh V.ι).obj ω' ≅ ((pullbackQCoh V.ι).obj ω)⟦n⟧) (f : W.GenericFunctions)
      (hf : ∀ η, f η ≠ 0), (s'.pullback V.ι).map ((ObjectProperty.ι _).mapIso φ) =
        ((s.pullback V.ι).shift n).smul
          (V.ι.genericPullback (isMaximallyDominating_of_flat V.ι) f)
          (V.ι.genericPullback_ne_zero _ hf) := by
  have hN (V : W.Opens) : IsNoetherian V.toScheme := isNoetherian_opens V
  obtain ⟨V, hx, n, ⟨φ⟩⟩ := exists_mem_pullbackQCoh_iso_shift hω hω' x
  have h1 := isDualizingComplex_shiftQCoh
    (isDualizingComplex_pullbackQCoh_of_isOpenImmersion V.ι hω) n
  obtain ⟨f, hf, h2⟩ := RationalSection.exists_eq_smul h1 ((s.pullback V.ι).shift n)
    ((s'.pullback V.ι).map ((ObjectProperty.ι _).mapIso φ))
  obtain ⟨g, hg, rfl⟩ := V.ι.exists_genericPullback_eq hf
  exact ⟨V, hx, n, φ, g, hg, h2⟩

/-- If $\varphi(s'|_V) = f s|_V$, then $K_W$ changes by $\operatorname{div}(f)$ on `V`. -/
theorem divisor_apply_eq_of_pullback_eq_smul (hω : IsDualizingComplex ω.obj)
    (hω' : IsDualizingComplex ω'.obj) {s : RationalSection ω.obj} {s' : RationalSection ω'.obj}
    {V : W.Opens} {n : ℤ} {φ : (pullbackQCoh V.ι).obj ω' ≅ ((pullbackQCoh V.ι).obj ω)⟦n⟧}
    {f : W.GenericFunctions} {hf : ∀ η, f η ≠ 0}
    (e : (s'.pullback V.ι).map ((ObjectProperty.ι _).mapIso φ) =
        ((s.pullback V.ι).shift n).smul
          (V.ι.genericPullback (isMaximallyDominating_of_flat V.ι) f)
          (V.ι.genericPullback_ne_zero _ hf)) {w : W} (hw : w ∈ V) :
    s'.divisor hω' w = W.orderAt f w + s.divisor hω w := by
  have := isNoetherian_opens V
  have h0 := isDualizingComplex_pullbackQCoh_of_isOpenImmersion V.ι hω
  have h0' := isDualizingComplex_pullbackQCoh_of_isOpenImmersion V.ι hω'
  have h1 := isDualizingComplex_shiftQCoh h0 n
  have h2 := (RationalSection.divisor_map h0' h1 ((ObjectProperty.ι _).mapIso φ)
    (s'.pullback V.ι)).symm.trans ((congrArg (RationalSection.divisor h1) e).trans
      ((RationalSection.divisor_smul h1 _ _ _).trans
        (congrArg _ (RationalSection.divisor_shift h0 n h1 (s.pullback V.ι)))))
  obtain ⟨v, rfl⟩ : ∃ v : V.toScheme, V.ι v = w := ⟨⟨w, hw⟩, rfl⟩
  have h3 := DFunLike.congr_fun h2 v
  rw [RationalSection.divisor_pullback_apply V.ι hω' h0' s' v] at h3
  refine h3.trans (congrArg₂ (· + ·) ?_ (RationalSection.divisor_pullback_apply V.ι hω h0 s v))
  exact orderAt_genericPullback V.ι _ f v

/-- If $\varphi(s'|_V) = f s|_V$, then $K_Y$ changes by $\operatorname{div}(h^*f)$ on
$h^{-1}(V)$. -/
theorem canonicalDivisor_apply_eq_of_pullback_eq_smul [IsNoetherian Y] [IsNormal Y]
    (h : Y ⟶ W) [IsProper h] (hh : IsBirational h) (hω : IsDualizingComplex ω.obj)
    (hω' : IsDualizingComplex ω'.obj) {s : RationalSection ω.obj} {s' : RationalSection ω'.obj}
    {V : W.Opens} {n : ℤ} {φ : (pullbackQCoh V.ι).obj ω' ≅ ((pullbackQCoh V.ι).obj ω)⟦n⟧}
    {f : W.GenericFunctions} {hf : ∀ η, f η ≠ 0}
    (e : (s'.pullback V.ι).map ((ObjectProperty.ι _).mapIso φ) =
        ((s.pullback V.ι).shift n).smul
          (V.ι.genericPullback (isMaximallyDominating_of_flat V.ι) f)
          (V.ι.genericPullback_ne_zero _ hf)) {y : Y} (hy : h y ∈ V) :
    canonicalDivisor h hh hω' s' y =
      Y.orderAt (h.genericPullback hh.isMaximallyDominating f) y +
            canonicalDivisor h hh hω s y := by
  have := isNoetherian_opens V
  have h0 := isDualizingComplex_pullbackQCoh_of_isOpenImmersion V.ι hω
  have h0' := isDualizingComplex_pullbackQCoh_of_isOpenImmersion V.ι hω'
  have h1 := isDualizingComplex_shiftQCoh h0 n
  have := isNoetherian_opens (h ⁻¹ᵁ V)
  have h2 := (canonicalDivisor_map (h ∣_ V) (hh.restrict V) h0' h1 (s'.pullback V.ι) φ).symm.trans
    ((congrArg (canonicalDivisor (h ∣_ V) (hh.restrict V) h1) e).trans
      ((canonicalDivisor_smul (h ∣_ V) (hh.restrict V) h1 _ _ _).trans
      (congrArg _ (canonicalDivisor_shift (h ∣_ V) (hh.restrict V) h0 (s.pullback V.ι) n h1))))
  obtain ⟨v, rfl⟩ : ∃ v : (h ⁻¹ᵁ V).toScheme, (h ⁻¹ᵁ V).ι v = y := ⟨⟨y, hy⟩, rfl⟩
  have h3 := DFunLike.congr_fun h2 v
  rw [canonicalDivisor_morphismRestrict h hh hω' s' V v] at h3
  refine h3.trans (congrArg₂ (· + ·) ?_ (canonicalDivisor_morphismRestrict h hh hω s V v))
  exact (congrArg (fun g ↦ orderAt g v)
    (genericPullback_morphismRestrict h hh V f)).trans
    (orderAt_genericPullback (h ⁻¹ᵁ V).ι _ _ v)

/-- Every point of `W` has an open neighbourhood `V` with a rational function `f` such that on `V`
the canonical divisors of `s'` and `s` differ by $\operatorname{div}(f)$ and, for every proper
birational morphism $h \colon Y \to W$, the canonical divisors of `Y` defined by the same rational
sections differ on $h^{-1}(V)$ by $\operatorname{div}(h^*f)$. -/
theorem exists_mem_divisor_eq_orderAt_add (hω : IsDualizingComplex ω.obj)
    (hω' : IsDualizingComplex ω'.obj) (s : RationalSection ω.obj) (s' : RationalSection ω'.obj)
    (x : W) : ∃ (V : W.Opens) (f : W.GenericFunctions), x ∈ V ∧ (∀ η, f η ≠ 0) ∧
      (∀ w ∈ V, s'.divisor hω' w = W.orderAt f w + s.divisor hω w) ∧
      ∀ (Y : Scheme.{u}) [IsNoetherian Y] [IsNormal Y] (h : Y ⟶ W) [IsProper h]
        (hh : IsBirational h) (y : Y), h y ∈ V → canonicalDivisor h hh hω' s' y =
          Y.orderAt (h.genericPullback hh.isMaximallyDominating f) y +
            canonicalDivisor h hh hω s y := by
  obtain ⟨V, hV, _, _, f, hf, e⟩ := exists_mem_pullback_eq_smul hω hω' s s' x
  exact ⟨V, f, hV, hf, fun w hw ↦ divisor_apply_eq_of_pullback_eq_smul hω hω' (hf := hf) e hw,
    fun Y _ _ h _ hh y hy ↦
      canonicalDivisor_apply_eq_of_pullback_eq_smul h hh hω hω' (hf := hf) e hy⟩

/-- **Remark 9.12** (`rem:vanishing-comparison`), the canonical divisors for two dualizing
complexes.

Source statement: "Near the points of codimension at most one, such a complex differs from
$\omega^\bullet_W$ by an invertible sheaf and a shift.  Hence, the canonical divisors agree up to a
Cartier divisor."

The first sentence is `Stacks.Duality.exists_mem_pullbackQCoh_iso_shift`, for the neighbourhoods of
all points.  By `AlgebraicGeometry.isRatCartier_logCanonicalDivisor` and
`AlgebraicGeometry.discrepancy_eq` the Cartier divisor changes neither the condition that
$K_W + \Delta$ is `ℚ`-Cartier nor the discrepancies.  Two sentences of the remark before
these are not stated: that a regular `W` is itself a regular base scheme in the sense of Kollár, and
that his canonical sheaf is the lowest cohomology sheaf of a dualizing complex. -/
@[paper Lan26m "rem:vanishing-comparison" "(canonical divisors)"]
theorem isLocallyPrincipal_divisor_sub_divisor (hω : IsDualizingComplex ω.obj)
    (hω' : IsDualizingComplex ω'.obj) (s : RationalSection ω.obj) (s' : RationalSection ω'.obj) :
    (s'.divisor hω' - s.divisor hω).IsLocallyPrincipal := fun x ↦ by
  obtain ⟨V, f, hx, hf, e, -⟩ := exists_mem_divisor_eq_orderAt_add hω hω' s s' x
  refine ⟨V, f, hx, hf, fun w hw ↦ ?_⟩
  have h1 : (s'.divisor hω' - s.divisor hω) w = W.orderAt f w :=
    sub_eq_iff_eq_add.2 (e w hw)
  simp [h1]

end AlgebraicGeometry
