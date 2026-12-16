/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.Algebra.Module.IPowerTorsion
import StacksFrontier.RingTheory.Dualizing.DerivedLocalization

/-!
# Modules killed by inverting an element

For a commutative ring `A`, an element `f` and an `A`-module `M`, the base change
`A[1/f] ⊗_A M` vanishes exactly when `M` is `(f)`-power torsion.  This file proves the direction
used to recognize `f`-power-torsion cohomology: if extension of scalars along `A → A[1/f]` kills
`M`, then `M` is `(f)`-power torsion in the sense of AxiomMath's `IsIPowerTorsion` (Stacks 05E6).

The proof identifies extension of scalars with localization of modules
(AxiomMath's `Dualizing.extendScalarsIsoLocalizedModuleFunctor`) and applies Mathlib's
`IsLocalizedModule.subsingleton_iff`.

## Main results

* `isIPowerTorsion_span_singleton_of_isZero_extendScalars`: if
  `(ModuleCat.extendScalars (algebraMap A (Localization.Away f))).obj M` is zero, then `M` is
  `(f)`-power torsion.

## References

* [Stacks Project, Tag 05E6](https://stacks.math.columbia.edu/tag/05E6)
-/

open CategoryTheory

universe u

/-- If extension of scalars along `A → A[1/f]` kills the `A`-module `M`, then `M` is
`(f)`-power torsion. -/
theorem isIPowerTorsion_span_singleton_of_isZero_extendScalars {A : Type u} [CommRing A] (f : A)
    (M : ModuleCat.{u} A)
    (hM : Limits.IsZero ((ModuleCat.extendScalars (algebraMap A (Localization.Away f))).obj M)) :
    IsIPowerTorsion A M (Ideal.span {f}) := by
  have hL := hM.of_iso
    ((Dualizing.extendScalarsIsoLocalizedModuleFunctor.{u, u} (Submonoid.powers f)).app M).symm
  rw [ModuleCat.localizedModuleFunctor_obj] at hL
  have := ModuleCat.subsingleton_of_isZero hL
  rw [isIPowerTorsion_span_singleton_iff]
  intro m
  obtain ⟨r, ⟨n, rfl⟩, hr⟩ :=
    (IsLocalizedModule.subsingleton_iff (Submonoid.powers f)
      (M.localizedModuleMkLinearMap (Submonoid.powers f))).1 this m
  exact ⟨n, hr⟩
