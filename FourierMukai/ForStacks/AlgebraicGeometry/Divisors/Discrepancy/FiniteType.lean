/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Pullback
public import FourierMukai.ForStacks.AlgebraicGeometry.Duality.ProperTrace.DualizingOpenImmersion
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.LocalRing
public import FourierMukai.Tags.Attribute
public import StacksFrontier.AlgebraicGeometry.Properties.Excellent
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.LocalRing
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Composition
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.NormalCompactification
import StacksFrontier.AlgebraicGeometry.Properties.ExcellentCriteria

/-!
# Discrepancies on models of finite type

Let `W` be a normal excellent scheme with a dualizing complex $\omega$ and a rational section `s`.
For a normal scheme `Y` which is separated, birational and of finite type over `W`, the complex
$f^!\omega$ is $j^*h^!\omega$ for a compactification $Y \xrightarrow{j} Z \xrightarrow{h} W$.  The
canonical divisor of `Y` associated with `s` is the divisor of the restriction to `Y` of the
rational section of $h^!\omega$ defined by `s`.

## Main results

* `AlgebraicGeometry.discrepancy_apply_of_isOpenImmersion`: the discrepancy on an open subscheme of
  a proper model is computed on this subscheme.
* `AlgebraicGeometry.discrepancy_eq_of_isOpenImmersion`: it does not depend on the proper model.
* `AlgebraicGeometry.exists_isNormal_isProper_discrepancy_eq`: every prime divisor on a normal model
  of finite type is the birational transform of one on a proper model, with the same discrepancy.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Remark 9.12.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 0F41, 0HAC, 07QV, 035S.

## Tags

discrepancy, compactification, birational morphism
-/

public section

open CategoryTheory Order
open Stacks.Duality AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W Y Z Z₁ Z₂ : Scheme.{u}} [IsNoetherian W] [IsNormal W] [IsNoetherian Y] [IsNormal Y]
  [IsNoetherian Z] [IsNormal Z] [IsNoetherian Z₁] [IsNormal Z₁] [IsNoetherian Z₂] [IsNormal Z₂]
  {ω : quasiCoherentDerivedCategory W} {Δ : AlgebraicCycle W ℚ}

/-- Let `Y` be an open subscheme of a proper model `h : Z ⟶ W` and `f : Y ⟶ W` the restriction of
`h`.  At the points of `Y` the discrepancy for `h` is the coefficient of $K_Y - f^*(K_W + \Delta)$,
where $K_Y$ is the divisor of the rational section of $f^!\omega = (h^!\omega)|_Y$ defined by `s`.
-/
theorem discrepancy_apply_of_isOpenImmersion (j : Y ⟶ Z) [IsOpenImmersion j] (h : Z ⟶ W)
    [IsProper h] (hh : IsBirational h) (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) {f : Y ⟶ W} (hf : j ≫ h = f)
    (hf' : IsMaximallyDominating f) (y : Y) :
    discrepancy h hh hω s hΔ (j y) =
      ((s.properShriek h hh hω).pullback j).divisor
        (isDualizingComplex_pullbackQCoh_of_isOpenImmersion j
          (isDualizingComplex_properShriek h ω hω)) y - ratCartierPullback f hf' hΔ y := by
  subst hf
  have h1 := (DFunLike.congr_fun (ratCartierPullback_comp j h
    (isMaximallyDominating_of_flat j) hh.isMaximallyDominating hf' hΔ) y).trans
      (ratCartierPullback_apply_of_isIso_stalkMap j _ _ y)
  rw [discrepancy, RationalSection.divisor_pullback_apply j
    (isDualizingComplex_properShriek h ω hω), h1]
  rfl

omit [IsNoetherian W] [IsNormal W] [IsNoetherian Y] [IsNormal Y] in
/-- The local ring of a point of a dense open subscheme `Y` of a model `Z` in the function field is
the same for `Y` and for `Z`. -/
theorem localRingInFunctionField_apply_of_isOpenImmersion (j : Y ⟶ Z) [IsOpenImmersion j]
    [IsDominant j] {h : Z ⟶ W} {f : Y ⟶ W} (hf : j ≫ h = f) (y : Y) {η : W}
    (hη : f (Y.componentGenericPoint y) = η) :
    ∃ hη' : h (Z.componentGenericPoint (j y)) = η,
      localRingInFunctionField h (j y) hη' = localRingInFunctionField f y hη := by
  have hj := isBirational_of_isOpenImmersion j
  have hη' : h (Z.componentGenericPoint (j y)) = η := by
    rw [← apply_componentGenericPoint hj, ← Scheme.Hom.comp_apply, hf, hη]
  exact ⟨hη', (localRingInFunctionField_comp hf hj y hη' hη).symm⟩

omit [IsNoetherian Y] [IsNormal Y] in
/-- **Remark 9.12** (`rem:vanishing-comparison`), the independence of the proper model.

Source statement: "Moreover, the discrepancy of a prime divisor depends only on its local ring in
the function field".

Here `Y` is a dense open subscheme of two proper models over `W`, and `y` is the generic point of a
prime divisor of `Y`.  For two proper models in general this is Lemma 9.13 (1),
`AlgebraicGeometry.discrepancy_eq_of_localRing_eq`. -/
@[paper Lan26m "rem:vanishing-comparison" "(independence of the compactification)"]
theorem discrepancy_eq_of_isOpenImmersion (hW : IsExcellentScheme W) (j₁ : Y ⟶ Z₁) (j₂ : Y ⟶ Z₂)
    [IsOpenImmersion j₁] [IsOpenImmersion j₂] [IsDominant j₁] [IsDominant j₂] (h₁ : Z₁ ⟶ W)
    (h₂ : Z₂ ⟶ W) [IsProper h₁] [IsProper h₂] (hh₁ : IsBirational h₁) (hh₂ : IsBirational h₂)
    (e : j₁ ≫ h₁ = j₂ ≫ h₂) (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) {y : Y} (hy : coheight y = 1) :
    discrepancy h₁ hh₁ hω s hΔ (j₁ y) = discrepancy h₂ hh₂ hω s hΔ (j₂ y) := by
  obtain ⟨hη₁, e₁⟩ := localRingInFunctionField_apply_of_isOpenImmersion j₁ (h := h₁) rfl y rfl
  obtain ⟨hη₂, e₂⟩ := localRingInFunctionField_apply_of_isOpenImmersion j₂ (h := h₂) e.symm y rfl
  refine discrepancy_eq_of_localRing_eq hW h₁ h₂ hh₁ hh₂ hω s hΔ
    ((Scheme.coheight_apply_of_isIso_stalkMap j₁ y).trans hy)
    ((Scheme.coheight_apply_of_isIso_stalkMap j₂ y).trans hy) ?_ hη₁ hη₂ (e₁.trans e₂.symm)
  rw [← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply]

/-- **Remark 9.12** (`rem:vanishing-comparison`), prime divisors on models of finite type.

Source statement: "Let $G$ be a prime divisor on a normal integral scheme $Y$ which is separated,
birational, and of finite type over $W$.  Then $G$ is the birational transform of a prime divisor
with the same discrepancy on a normal integral scheme proper and birational over $W$. […] The
closure of $G$ in $\overline{Y}$ has the same local ring as $G$."

One proper model `Z` serves for all prime divisors of `Y`.  The prime divisor `G` is given by its
generic point `y`; the point `j y` is the generic point of the closure of `G` in `Z`, and both have
the same local ring in the function field.  The discrepancy of `G` is the coefficient of $K_Y -
f^*(K_W + \Delta)$, where $K_Y$ is the divisor of the rational section of $f^!\omega =
(h^!\omega)|_Y$ defined by `s`.  By `AlgebraicGeometry.discrepancy_eq_of_isOpenImmersion` this
number does not depend on `Z`. -/
@[paper Lan26m "rem:vanishing-comparison" "(prime divisors on models of finite type)"]
theorem exists_isNormal_isProper_discrepancy_eq (hW : IsExcellentScheme W) (f : Y ⟶ W)
    [IsSeparated f] [LocallyOfFiniteType f] (hf : IsBirational f) (hω : IsDualizingComplex ω.obj)
    (s : RationalSection ω.obj) (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) :
    ∃ (Z : Scheme.{u}) (_ : IsNoetherian Z) (_ : IsNormal Z) (j : Y ⟶ Z) (h : Z ⟶ W)
      (_ : IsOpenImmersion j) (_ : IsDominant j) (_ : IsProper h) (hh : IsBirational h),
      j ≫ h = f ∧ ∀ y : Y, coheight y = 1 → coheight (j y) = 1 ∧
        (∃ hη : h (Z.componentGenericPoint (j y)) = f (Y.componentGenericPoint y),
          localRingInFunctionField h (j y) hη = localRingInFunctionField f y rfl) ∧
        discrepancy h hh hω s hΔ (j y) = ((s.properShriek h hh hω).pullback j).divisor
          (isDualizingComplex_pullbackQCoh_of_isOpenImmersion j
            (isDualizingComplex_properShriek h ω hω)) y -
              ratCartierPullback f hf.isMaximallyDominating hΔ y := by
  obtain ⟨Z, _, _, j, h, _, _, _, hh, e⟩ := exists_isNormal_isProper_isBirational_comp_eq
    hW.isQuasiExcellentScheme.isNagataScheme f hf
  exact ⟨Z, ‹_›, ‹_›, j, h, ‹_›, ‹_›, ‹_›, hh, e, fun y hy ↦
    ⟨(Scheme.coheight_apply_of_isIso_stalkMap j y).trans hy,
      localRingInFunctionField_apply_of_isOpenImmersion j e y rfl,
      discrepancy_apply_of_isOpenImmersion j h hh hω s hΔ e _ y⟩⟩

end AlgebraicGeometry
