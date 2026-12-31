/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/HomLocalizationSurjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Coextension of scalars along a surjection commutes with localization

Let `A → B` be a surjection of commutative rings with `A` Noetherian, `q` a prime of `B` and `p` its
preimage in `A`.  Then `B_q` is the localization of the `A`-module `B` at `p`, and `B` is finitely
presented over `A`, so `Hom_A(B, -)` commutes with this localization.

## Main results

* `Dualizing.isLocalization_algebraMapSubmonoid_primeCompl`: `B_q` is the localization of `B` at the
  image of `A ∖ p`.
* `Dualizing.exists_linearEquiv_hom_localization_of_surjective`:
  `A_p ⊗_A Hom_A(B, M) ≃ Hom_{A_p}(B_q, A_p ⊗_A M)`.

## References

* [Stacks Project, Tag 0BZM](https://stacks.math.columbia.edu/tag/0BZM)
* [Stacks Project, Tag 0A6A](https://stacks.math.columbia.edu/tag/0A6A)
* [Stacks Project, Tag 0A7Y](https://stacks.math.columbia.edu/tag/0A7Y)
-/

@[expose] public section

open TensorProduct

universe u v

namespace Dualizing

/-- For a surjection `A → B` and a prime `q` of `B` with preimage `p`, the local ring `B_q` is the
localization of `B` at the image of `A ∖ p`. -/
theorem isLocalization_algebraMapSubmonoid_primeCompl {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (hf : Function.Surjective (algebraMap A B)) (q : PrimeSpectrum B)
    (Bq : Type u) [CommRing Bq] [Algebra B Bq] [IsLocalization q.asIdeal.primeCompl Bq] :
    IsLocalization
      (Algebra.algebraMapSubmonoid B
        (PrimeSpectrum.comap (algebraMap A B) q).asIdeal.primeCompl) Bq := by
  have h : Algebra.algebraMapSubmonoid B
      (PrimeSpectrum.comap (algebraMap A B) q).asIdeal.primeCompl = q.asIdeal.primeCompl :=
    Ideal.map_primeCompl_comap_of_surjective _ hf q.asIdeal
  rw [h]
  infer_instance

/-- **Hom from a quotient commutes with localization** ([EGA, 0 1.5.3]).  Let `A → B` be a
surjection with `A` Noetherian, `q` a prime of `B` with preimage `p`, and `A_p`, `B_q`
localizations.  For every `A`-module `M` there is an isomorphism `A_p ⊗_A Hom_A(B, M) ≃
Hom_{A_p}(B_q, A_p ⊗_A M)` which maps `1 ⊗ φ` to the homomorphism with `b ↦ 1 ⊗ φ b`. -/
theorem exists_linearEquiv_hom_localization_of_surjective {A B : Type u} [CommRing A]
    [CommRing B] [Algebra A B] [IsNoetherianRing A]
    (hf : Function.Surjective (algebraMap A B)) (q : PrimeSpectrum B)
    (Ap Bq : Type u) [CommRing Ap] [CommRing Bq] [Algebra A Ap] [Algebra B Bq] [Algebra A Bq]
    [Algebra Ap Bq] [IsScalarTower A B Bq] [IsScalarTower A Ap Bq]
    [IsLocalization (PrimeSpectrum.comap (algebraMap A B) q).asIdeal.primeCompl Ap]
    [IsLocalization q.asIdeal.primeCompl Bq]
    (M : Type v) [AddCommGroup M] [Module A M] :
    ∃ e : TensorProduct A Ap (B →ₗ[A] M) ≃ₗ[A] (Bq →ₗ[Ap] TensorProduct A Ap M),
      ∀ (φ : B →ₗ[A] M) (b : B), e (1 ⊗ₜ[A] φ) (algebraMap B Bq b) = 1 ⊗ₜ[A] φ b := by
  have hS := isLocalization_algebraMapSubmonoid_primeCompl hf q Bq
  have hfin : Module.Finite A B := Module.Finite.of_surjective (Algebra.linearMap A B) hf
  have hfp : Module.FinitePresentation A B := Module.finitePresentation_of_finite A B
  set S := (PrimeSpectrum.comap (algebraMap A B) q).asIdeal.primeCompl
  have hB : IsLocalizedModule S ((Algebra.linearMap B Bq).restrictScalars A) :=
    IsLocalizedModule.restrictScalars _ (Algebra.linearMap B Bq)
  have hT : IsLocalizedModule S (TensorProduct.mk A Ap (B →ₗ[A] M) 1) :=
    IsLocalization.tensorProduct_isLocalizedModule _ Ap
  let g := IsLocalizedModule.mapExtendScalars S
    ((Algebra.linearMap B Bq).restrictScalars A) (TensorProduct.mk A Ap M 1) Ap
  refine ⟨IsLocalizedModule.linearEquiv S (TensorProduct.mk A Ap (B →ₗ[A] M) 1) g, fun φ b ↦ ?_⟩
  exact (congrArg (fun z ↦ z (algebraMap B Bq b))
    (IsLocalizedModule.linearEquiv_apply S (TensorProduct.mk A Ap (B →ₗ[A] M) 1) g φ)).trans
    (IsLocalizedModule.map_apply _ ((Algebra.linearMap B Bq).restrictScalars A)
      (TensorProduct.mk A Ap M 1) φ b)

end Dualizing
