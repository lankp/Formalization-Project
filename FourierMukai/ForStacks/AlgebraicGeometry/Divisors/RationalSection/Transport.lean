/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Divisor
public import FourierMukai.ForStacks.AlgebraicGeometry.Modules.StalkSpecialization.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.ModuleOrder.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Basic

/-!
# Canonical divisors and morphisms which are isomorphisms of local rings

Let $h \colon Y \to W$ be a morphism of normal locally Noetherian schemes which induces an
isomorphism of the local rings at `y`.  If a rational section `s'` on `Y` corresponds to a rational
section `s` on `W` under semilinear maps of the stalks which are compatible with the specialization
to `y`, then the two canonical divisors have the same coefficients at `y` and `h y`.

## Main results

* `AlgebraicGeometry.RationalSection.divisor_apply_eq_orderAt`: the coefficients of the canonical
  divisor, computed with any generic point which specializes to the given point.
* `AlgebraicGeometry.RationalSection.divisor_apply_eq_divisor_apply`: the comparison.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.9 (1).
-/

public section

open CategoryTheory Order
open Stacks.Duality Stacks.ModuleSkyscraper
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules

universe w w' u

namespace AlgebraicGeometry.RationalSection

variable {W Y : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W]
  [HasDerivedCategory.{w} W.Modules] {ω : DerivedCategory W.Modules}

/-- At a point `x` of codimension one a rational section is `f g` for a generator `g` of the stalk
at `x` and a rational function `f` whose order at `x` is the coefficient of the canonical divisor.
-/
theorem exists_eq_smul_specializationMap (hω : IsDualizingComplex ω) (s : RationalSection ω) {x : W}
    (hx : coheight x = 1) {η : genericPoints W} (h : η.1 ⤳ x) :
    ∃ (g : (modulesStalkFunctor W x).obj (cohomologySheaf ω (s.degree η))) (f : W.GenericFunctions),
      Submodule.span (W.presheaf.stalk x) {g} = ⊤ ∧ f η ≠ 0 ∧
        s.val η = f η • specializationMap _ h g ∧ W.orderAt f x = s.divisor hω x := by
  obtain rfl := eq_componentGenericPoint h
  exact s.isOrderAt_divisor hω hx

/-- If a rational section is `f g` for a generator `g` of the stalk at `x`, then the coefficient of
the canonical divisor at `x` is the order of `f`. -/
theorem divisor_apply_eq_orderAt (hω : IsDualizingComplex ω) (s : RationalSection ω) {x : W}
    (hx : coheight x = 1) {η : genericPoints W} (h : η.1 ⤳ x) {m : ℤ} (hm : s.degree η = m)
    {g : (modulesStalkFunctor W x).obj (cohomologySheaf ω m)}
    (hg : Submodule.span (W.presheaf.stalk x) {g} = ⊤) {f : W.GenericFunctions} (hf : f η ≠ 0)
    (hs : hm ▸ s.val η = f η • specializationMap _ h g) : s.divisor hω x = W.orderAt f x := by
  subst hm
  obtain rfl := eq_componentGenericPoint h
  exact (s.isOrderAt_divisor hω hx).unique (s.ne_zero _) ⟨g, f, hg, hf, hs, rfl⟩

variable [IsNormal Y] [IsLocallyNoetherian Y] [HasDerivedCategory.{w'} Y.Modules]
  {ω' : DerivedCategory Y.Modules}

/-- **Coefficients at points with the same local ring**: let `h` induce an isomorphism of the local
rings at `y`, and let `a` and `b` be semilinear maps from the stalks of $H^m(\omega)$ at `h y` and
`h ζ` to the stalks of $H^m(\omega')$ at `y` and `ζ`, for the generic point `ζ` of the component of
`y`.  If they are compatible with the specialization maps, `a` is surjective and `b` maps `s` to
`s'`, then the canonical divisor of `s'` has at `y` the coefficient of the canonical divisor of `s`
at `h y`. -/
theorem divisor_apply_eq_divisor_apply (h : Y ⟶ W) (hω : IsDualizingComplex ω)
    (hω' : IsDualizingComplex ω') (s : RationalSection ω) (s' : RationalSection ω') {y : Y}
    [IsIso (h.stalkMap y)] (hh : IsMaximallyDominating h)
    {ζ : genericPoints Y} (hζ : ζ.1 ⤳ y)
    (hm' : s'.degree ζ = s.degree ⟨h ζ.1, hh.mapsTo ζ.2⟩)
    (a : (modulesStalkFunctor W (h y)).obj (cohomologySheaf ω (s.degree ⟨h ζ.1, hh.mapsTo ζ.2⟩)) ⟶
      (ModuleCat.restrictScalars (h.stalkMap y).hom).obj
        ((modulesStalkFunctor Y y).obj (cohomologySheaf ω' (s.degree ⟨h ζ.1, hh.mapsTo ζ.2⟩))))
    (b : (modulesStalkFunctor W (h ζ.1)).obj (cohomologySheaf ω (s.degree ⟨h ζ.1, hh.mapsTo ζ.2⟩)) ⟶
      (ModuleCat.restrictScalars (h.stalkMap ζ.1).hom).obj
        ((modulesStalkFunctor Y ζ.1).obj (cohomologySheaf ω' (s.degree ⟨h ζ.1, hh.mapsTo ζ.2⟩))))
    (ha : Function.Surjective a)
    (hab : ∀ g, specializationMap _ hζ (a g) = b (specializationMap _ (hζ.map h.continuous) g))
    (hs : hm' ▸ s'.val ζ = b (s.val ⟨h ζ.1, hh.mapsTo ζ.2⟩)) :
    s'.divisor hω' y = s.divisor hω (h y) := by
  by_cases hy : coheight y = 1
  swap
  · rw [not_not.1 fun h0 ↦ hy (s'.isWeilDivisor_divisor hω' h0),
      not_not.1 fun h0 ↦ hy ((coheight_apply_of_isIso_stalkMap h y).symm.trans
        (s.isWeilDivisor_divisor hω h0))]
  obtain ⟨g, f, hg, hf, hsf, hn⟩ := s.exists_eq_smul_specializationMap hω
    ((coheight_apply_of_isIso_stalkMap h y).trans hy) (η := ⟨h ζ.1, hh.mapsTo ζ.2⟩)
      (hζ.map h.continuous)
  rw [← hn, ← orderAt_genericPullback h hh f y]
  refine s'.divisor_apply_eq_orderAt hω' hy hζ hm' (g := a g) ?_ ?_ ?_
  · refine Submodule.eq_top_iff'.2 fun c ↦ ?_
    obtain ⟨c, rfl⟩ := ha c
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (hg ▸ Submodule.mem_top : c ∈ _)
    exact Submodule.mem_span_singleton.2 ⟨h.stalkMap y r, (a.hom.map_smul r g).symm⟩
  · obtain ⟨b, hb⟩ := (isField_stalk_of_mem_genericPoints (hh.mapsTo ζ.2)).mul_inv_cancel hf
    refine left_ne_zero_of_mul_eq_one (b := h.stalkMap ζ.1 b) ?_
    exact (map_mul (h.stalkMap ζ.1).hom _ _).symm.trans ((congrArg _ hb).trans (map_one _))
  · exact hs.trans ((congrArg b hsf).trans ((b.hom.map_smul _ _).trans
      (congrArg (fun c ↦ h.stalkMap ζ.1 (f ⟨h ζ.1, hh.mapsTo ζ.2⟩) • c) (hab g).symm)))

end AlgebraicGeometry.RationalSection
