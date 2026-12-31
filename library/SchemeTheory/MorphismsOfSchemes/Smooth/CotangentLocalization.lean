/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Smooth/CotangentLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Basic
public import Preliminaries.Tags.StacksAttribute

/-!
# Derivations of a localization

A derivation of a ring `S` with values in a module over a localization `S'` of `S` extends uniquely
to `S'`.

## Main definitions

* `DCAG.Smooth.derivationLocalizationLift`: the extension.

## Main results

* `DCAG.Smooth.eq_zero_of_leibniz_of_apply_algebraMap_eq_zero`: a map on `S'` that satisfies the
  Leibniz rule and vanishes on `S` is zero.
* `DCAG.Smooth.derivationLocalizationLift_apply`: the value of the extension on `S`.
-/

@[expose] public section

universe u

namespace DCAG.Smooth

section Primitive

variable {S N : Type*} (S' : Type*) [CommRing S] [CommRing S'] [AddCommGroup N] [Algebra S S']
  [Module S N] [Module S' N] [IsScalarTower S S' N]

/-- For the localization `S'` of `S` at `p`, an element of `p` acts invertibly on every `S'`-module.
-/
theorem isUnit_algebraMap_moduleEnd (p : Submonoid S) [IsLocalization p S'] (x : p) :
    IsUnit (algebraMap S (Module.End S N) (x : S)) := by
  have h : (algebraMap S (Module.End S N)) (x : S)
      = Algebra.lsmul S S N (algebraMap S S' (x : S)) := by ext n; simp
  rw [h]
  exact (IsLocalization.map_units S' x).map (Algebra.lsmul S S N : S' →ₐ[S] Module.End S N)

/-- For the localization `S'` of `S` at `p`, an element of `p` acts injectively on every
`S'`-module. -/
theorem smul_injective_of_isLocalization (p : Submonoid S) [IsLocalization p S'] (x : p) :
    Function.Injective fun n : N ↦ (x : S) • n := by
  have h := (Module.End.isUnit_iff _).mp (isUnit_algebraMap_moduleEnd S' (N := N) p x)
  exact fun n₁ n₂ hn ↦ h.1 (by simpa [Module.algebraMap_end_apply] using hn)

/-- A map from a localization `S'` of `S` to an `S'`-module that satisfies the Leibniz rule and
vanishes on `S` is zero. Additivity is not assumed. -/
theorem eq_zero_of_leibniz_of_apply_algebraMap_eq_zero (p : Submonoid S) [IsLocalization p S']
    (d : S' → N) (hmul : ∀ x y : S', d (x * y) = x • d y + y • d x)
    (h : ∀ b : S, d (algebraMap S S' b) = 0) (y : S') : d y = 0 := by
  obtain ⟨⟨x, s⟩, hs⟩ := IsLocalization.surj p y
  have hleib := hmul y (algebraMap S S' (s : S))
  rw [hs, h x, h s, smul_zero, zero_add] at hleib
  refine smul_injective_of_isLocalization S' p s ?_
  change (s : S) • d y = (s : S) • (0 : N)
  rw [← IsScalarTower.algebraMap_smul S' (s : S) (d y), ← hleib, smul_zero]

end Primitive

section Localization

variable {R S N : Type*} (S' : Type*) [CommRing R] [CommRing S] [CommRing S'] [AddCommGroup N]
  [Algebra R S] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S']
  [Module S N] [Module S' N] [IsScalarTower S S' N] [Module R N] [IsScalarTower R S N]

/-- The extension to a localization `S'` of an `R`-derivation of `S` with values in an `S'`-module.
-/
noncomputable def derivationLocalizationLift (p : Submonoid S) [IsLocalization p S']
    (δ : Derivation R S N) : Derivation R S' N :=
  have := IsScalarTower.to₁₃₄ R S S' N
  KaehlerDifferential.linearMapEquivDerivation R S'
    ((IsLocalizedModule.lift p (KaehlerDifferential.map R R S S')
      δ.liftKaehlerDifferential (isUnit_algebraMap_moduleEnd S' p)).extendScalarsOfIsLocalization
        p S')

/-- The extension of a derivation to a localization of `S` agrees with it on `S`. -/
theorem derivationLocalizationLift_apply (p : Submonoid S) [IsLocalization p S']
    (δ : Derivation R S N) (b : S) :
    derivationLocalizationLift S' p δ (algebraMap S S' b) = δ b := by
  have := IsScalarTower.to₁₃₄ R S S' N
  have h : (IsLocalizedModule.lift p (KaehlerDifferential.map R R S S')
        δ.liftKaehlerDifferential (isUnit_algebraMap_moduleEnd S' (N := N) p))
          (KaehlerDifferential.map R R S S' (KaehlerDifferential.D R S b)) = δ b := by
    rw [← LinearMap.comp_apply, IsLocalizedModule.lift_comp]
    exact Derivation.liftKaehlerDifferential_comp_D δ b
  rw [derivationLocalizationLift, KaehlerDifferential.linearMapEquivDerivation_apply_apply,
    ← KaehlerDifferential.map_D R R S S' b, LinearMap.extendScalarsOfIsLocalization_apply', h]

end Localization

end DCAG.Smooth

end
