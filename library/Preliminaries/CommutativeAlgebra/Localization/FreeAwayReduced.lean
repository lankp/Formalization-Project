/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Localization/FreeAwayReduced.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.Localization.Free

/-!
# Generic freeness over a reduced Noetherian ring

## Main results

* `Module.Free.of_isLocalizedModule_of_free_localizedModule`: freeness of a localized module does
  not depend on the model of the localization.
* `Module.exists_ne_zero_free_localizedModule_away_of_isReduced`: let `M` be a finite module over a
  nonzero reduced Noetherian ring `A`. Then `M_f` is free over `A_f` for some `f ≠ 0`.
-/

@[expose] public section

open Module TensorProduct

/-- Let `M → M'` be a localization at `S`, with `M'` a module over a localization `Rₛ` of `R`. If
`LocalizedModule S M` is free over `Localization S`, then `M'` is free over `Rₛ`. -/
theorem Module.Free.of_isLocalizedModule_of_free_localizedModule {R : Type*} [CommRing R]
    (S : Submonoid R) (Rₛ : Type*) [CommRing Rₛ] [Algebra R Rₛ] [IsLocalization S Rₛ] {M M' : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [Module Rₛ M']
    [IsScalarTower R Rₛ M'] (f : M →ₗ[R] M') [IsLocalizedModule S f]
    [Module.Free (Localization S) (LocalizedModule S M)] : Module.Free Rₛ M' := by
  let e : Localization S ≃ₐ[R] Rₛ := IsLocalization.algEquiv S _ _
  let : Algebra (Localization S) Rₛ := e.toRingHom.toAlgebra
  have : IsScalarTower R (Localization S) Rₛ :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (e.commutes r).symm
  have : Module.Free (Localization S) (Localization S ⊗[R] M) := .of_equiv
    (IsLocalizedModule.isBaseChange S (Localization S) (LocalizedModule.mkLinearMap S M)).equiv.symm
  exact .of_equiv ((AlgebraTensorModule.cancelBaseChange R (Localization S) Rₛ Rₛ M).trans
    (IsLocalizedModule.isBaseChange S Rₛ f).equiv)

/-- Let `M` be a finite module over a nonzero reduced Noetherian ring `A`. Then `M_f` is free over
`A_f` for some `f ≠ 0`. -/
theorem Module.exists_ne_zero_free_localizedModule_away_of_isReduced (A : Type*) [CommRing A]
    [IsReduced A] [IsNoetherianRing A] [Nontrivial A] (M : Type*) [AddCommGroup M] [Module A M]
    [Module.Finite A M] :
    ∃ f : A, f ≠ 0 ∧ Module.Free (Localization.Away f) (LocalizedModule.Away f M) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  obtain ⟨p, hp, -⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A)) (J := m) bot_le
  have hpp : p.IsPrime := hp.1.1
  have : Subsingleton (PrimeSpectrum (Localization.AtPrime p)) :=
    IsLocalization.subsingleton_primeSpectrum_of_mem_minimalPrimes p hp _
  have : Ring.KrullDimLE 0 (Localization.AtPrime p) := inferInstance
  have hfield : IsField (Localization.AtPrime p) := Ring.KrullDimLE.isField_of_isReduced
  let := hfield.toField
  have : Module.FinitePresentation A M := Module.finitePresentation_of_finite A M
  obtain ⟨f, hf, hfree, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl M) (Localization.AtPrime p)
  exact ⟨f, fun h0 ↦ hf (h0 ▸ p.zero_mem), hfree⟩
