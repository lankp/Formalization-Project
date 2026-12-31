/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.LocalRing.ResidueField.Instances
import Mathlib.RingTheory.TensorProduct.Quotient
import Preliminaries.CommutativeAlgebra.GeometricallyReduced.SeparableBaseChange
import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom

/-!
# Regular local rings under a flat base change with separable residue field extension

Let `(R, 𝔪, k) → (R', 𝔪', k')` be a local homomorphism of local rings with `𝔪R' = 𝔪'` such that
`k'/k` is separable algebraic, and let `A` be a local ring over `R`.  For a local ring `C` of
`A ⊗[R] R'` over the closed point of `R'`, the closed fibre of `A → C` is a field.  If `A → C` is
flat and `A` and `C` are Noetherian, then `C` is regular if `A` is.

## Main results

* `IsLocalRing.map_maximalIdeal_eq_of_isLocalization_tensorProduct`: the closed fibre.
* `IsRegularLocalRing.of_isLocalization_tensorProduct`: regularity.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, proof of Lemma 2.19.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 030U and 031E.

## Tags

regular local ring, separable extension, base change
-/

public section

open IsLocalRing TensorProduct

universe u

variable {R R' A C : Type u} [CommRing R] [CommRing R'] [CommRing A] [CommRing C]
  [IsLocalRing R] [IsLocalRing R'] [IsLocalRing A] [IsLocalRing C]
  [Algebra R R'] [Algebra R A] [Algebra A C]
  [IsLocalHom (algebraMap R R')] [IsLocalHom (algebraMap R A)]

namespace IsLocalRing

/-- If `𝔪R' = 𝔪'`, then `K ⊗[R] R' = K ⊗[k] k'` for a field `K` over `k`. -/
private theorem nonempty_tensorProduct_residueField_ringEquiv
    (h : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R') :
    Nonempty (ResidueField A ⊗[R] R' ≃+*
      ResidueField A ⊗[ResidueField R] ResidueField R') := by
  let e₁ : (ResidueField R ⊗[R] R') ≃ₐ[R] ResidueField R' :=
    ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor R' (maximalIdeal R)).symm.restrictScalars
      R).trans ((Ideal.quotientEquivAlgOfEq R' h).restrictScalars R)
  let e₂ : (ResidueField R ⊗[R] R') ≃ₐ[ResidueField R] ResidueField R' :=
    e₁.extendScalarsOfSurjective residue_surjective
  exact ⟨((Algebra.TensorProduct.cancelBaseChange R (ResidueField R) (ResidueField A)
    (ResidueField A) R').symm.toRingEquiv).trans
      (Algebra.TensorProduct.congr
        (AlgEquiv.refl : ResidueField A ≃ₐ[ResidueField A] ResidueField A) e₂).toRingEquiv⟩

/-- If `𝔪R' = 𝔪'` and `k'/k` is separable algebraic, then the closed fibre of
`A → A ⊗[R] R'` is reduced and each of its prime ideals is maximal. -/
private theorem isRadical_and_forall_isMaximal_map_maximalIdeal_tensorProduct
    (h : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R')
    [Algebra.IsSeparable (ResidueField R) (ResidueField R')] :
    ((maximalIdeal A).map (algebraMap A (A ⊗[R] R'))).IsRadical ∧
      ∀ P : Ideal (A ⊗[R] R'), P.IsPrime →
        (maximalIdeal A).map (algebraMap A (A ⊗[R] R')) ≤ P → P.IsMaximal := by
  obtain ⟨e⟩ := nonempty_tensorProduct_residueField_ringEquiv (A := A) h
  let J := (maximalIdeal A).map (algebraMap A (A ⊗[R] R'))
  let e' : (A ⊗[R] R') ⧸ J ≃+* ResidueField A ⊗[ResidueField R] ResidueField R' :=
    (Algebra.TensorProduct.quotientTensorEquiv (R := R) R R' A
      (maximalIdeal A)).symm.toRingEquiv.trans e
  have : IsReduced (ResidueField R' ⊗[ResidueField R] ResidueField A) :=
    DCAG.GeometricallyReduced.SeparableBaseChange.isReduced_tensorProduct_of_isSeparable
  refine ⟨(Ideal.isRadical_iff_quotient_reduced J).2 (isReduced_of_injective
    (e'.trans (Algebra.TensorProduct.comm _ _ _).toRingEquiv) (RingEquiv.injective _)),
      fun P hP hJ ↦ ?_⟩
  -- the prime ideals of an integral algebra over a field are maximal
  let π := e'.toRingHom.comp (Ideal.Quotient.mk J)
  have hπ : Function.Surjective π := e'.surjective.comp Ideal.Quotient.mk_surjective
  have hker : RingHom.ker π ≤ P := by
    rwa [RingHom.ker_equiv_comp, Ideal.mk_ker]
  have := Ideal.map_isPrime_of_surjective hπ hker
  have : (P.map π).IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap
    (algebraMap (ResidueField A) _) (algebraMap_isIntegral_iff.2 inferInstance) _
    (Ideal.isMaximal_iff_isPrime.2 inferInstance)
  rw [← Ideal.comap_map_of_surjective' π hπ P |>.trans (sup_eq_left.2 hker)]
  exact Ideal.comap_isMaximal_of_surjective π hπ

variable (ψ : A ⊗[R] R' →+* C) (hψ : ψ.comp Algebra.TensorProduct.includeLeftRingHom =
  algebraMap A C) (hC : letI := ψ.toAlgebra; IsLocalization.AtPrime C ((maximalIdeal C).comap ψ))
  [IsLocalHom (algebraMap A C)]

include hψ hC in
/-- Let `(R, 𝔪, k) → (R', 𝔪', k')` be a local homomorphism of local rings with `𝔪R' = 𝔪'` and `k'/k`
separable algebraic, `R → A` a local homomorphism of local rings, and `C` a localization of
`A ⊗[R] R'` at a prime ideal such that `A → C` is local. Then the maximal ideal of `A` generates
that of `C`. -/
theorem map_maximalIdeal_eq_of_isLocalization_tensorProduct
    (h : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R')
    [Algebra.IsSeparable (ResidueField R) (ResidueField R')] :
    (maximalIdeal A).map (algebraMap A C) = maximalIdeal C := by
  obtain ⟨hrad, hmax⟩ := isRadical_and_forall_isMaximal_map_maximalIdeal_tensorProduct (A := A) h
  let J := (maximalIdeal A).map (algebraMap A (A ⊗[R] R'))
  let : Algebra (A ⊗[R] R') C := ψ.toAlgebra
  let q := (maximalIdeal C).comap ψ
  have hloc : IsLocalization.AtPrime C q := hC
  have hJ : (maximalIdeal A).map (algebraMap A C) = J.map ψ := by
    rw [Ideal.map_map]
    exact congrArg (Ideal.map · _) hψ.symm
  have hJrad : (J.map ψ).IsRadical := by
    rw [← Ideal.radical_eq_iff]
    exact (IsLocalization.map_radical q.primeCompl C J).symm.trans
      (congrArg (Ideal.map ψ) hrad.radical)
  refine le_antisymm (((local_hom_TFAE (algebraMap A C)).out 1 3).1 ‹_›) ?_
  rw [hJ, ← hJrad.radical, Ideal.radical_eq_sInf]
  refine le_sInf fun Q ⟨hJQ, hQ⟩ ↦ ?_
  have hle : Q ≤ maximalIdeal C := le_maximalIdeal hQ.ne_top
  have hq : Q.comap ψ = q := (hmax _ (hQ.comap ψ) (Ideal.map_le_iff_le_comap.1 hJQ)).eq_of_le
    (Ideal.IsPrime.ne_top ((maximalIdeal.isMaximal C).isPrime.comap ψ)) (Ideal.comap_mono hle)
  rw [← IsLocalization.map_under q.primeCompl C Q]
  exact (IsLocalization.map_under q.primeCompl C (maximalIdeal C)).ge.trans
    (Ideal.map_mono hq.ge)

end IsLocalRing

variable (ψ : A ⊗[R] R' →+* C) (hψ : ψ.comp Algebra.TensorProduct.includeLeftRingHom =
  algebraMap A C) (hC : letI := ψ.toAlgebra; IsLocalization.AtPrime C ((maximalIdeal C).comap ψ))
  [IsLocalHom (algebraMap A C)]

include hψ hC in
/-- In the situation of `IsLocalRing.map_maximalIdeal_eq_of_isLocalization_tensorProduct`, suppose
that `C` is Noetherian and flat over `A`. If `A` is regular, then so is `C` ([Stacks, Tag 031E],
which is AxiomMath's `isRegularLocalRing_of_flat_of_closedFibre`). -/
theorem IsRegularLocalRing.of_isLocalization_tensorProduct [IsNoetherianRing C] [Module.Flat A C]
    (h : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R')
    [Algebra.IsSeparable (ResidueField R) (ResidueField R')] (hA : IsRegularLocalRing A) :
    IsRegularLocalRing C := by
  have hm := map_maximalIdeal_eq_of_isLocalization_tensorProduct ψ hψ hC h
  refine isRegularLocalRing_of_flat_of_closedFibre A C hA ?_ ‹_›
  have : IsRegularLocalRing (ResidueField C) := inferInstance
  exact IsRegularLocalRing.of_ringEquiv (R := ResidueField C) (Ideal.quotEquivOfEq hm.symm)
