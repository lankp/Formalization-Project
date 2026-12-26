/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.Algebra.Category.ModuleCat.ExtBaseChange
public import FourierMukai.ForMathlib.RingTheory.LengthSemilinear
public import FourierMukai.ForMathlib.RingTheory.LocalRing.Complexity
public import FourierMukai.ForMathlib.RingTheory.LocalRing.ResidueFieldBaseChange
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.LocalRing.LocalSubring

/-!
# Betti numbers of the residue field under flat base change and completion

Let $f \colon R \to S$ be a flat local homomorphism of local rings with
$\mathfrak m_R S = \mathfrak m_S$ and the same residue field.  Then the Betti numbers of the
residue fields agree: $\beta_n^S(k_S) = \beta_n^R(k_R)$.  In particular a Noetherian local ring
and its completion have the same Betti numbers and Poincaré series of the residue field.

## Main results

* `IsLocalRing.bettiNumber_residueField_eq_of_flat`: invariance along `f`.
* `IsLocalRing.bettiNumber_adicCompletion`, `IsLocalRing.poincareSeries_adicCompletion`:
  invariance under completion.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Remark 7.1.2.

## Tags

Betti number, completion, flat base change
-/

@[expose] public section

universe u

open CategoryTheory Abelian

namespace IsLocalRing

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
variable [IsLocalRing R] [IsLocalRing S] [IsLocalHom f]

omit [IsLocalRing R] [IsLocalHom f] in
/-- The maximal ideal annihilates $\operatorname{Ext}^n_S(M, k_S)$. -/
theorem smul_ext_residueField_eq_zero (M : ModuleCat.{u} S) (n : ℕ) (s : S)
    (hs : s ∈ maximalIdeal S) (x : Ext.{u} M (ModuleCat.of S (ResidueField S)) n) : s • x = 0 := by
  have h : s • 𝟙 (ModuleCat.of S (ResidueField S)) = 0 := by
    ext y
    change s • y = 0
    obtain ⟨y, rfl⟩ := residue_surjective y
    rw [Algebra.smul_def, ResidueField.algebraMap_eq, (residue_eq_zero_iff s).mpr hs, zero_mul]
  rw [Ext.smul_eq_comp_mk₀, h, Ext.mk₀_zero, Ext.comp_zero]

/-- For a local homomorphism `f : R →+* S` with $\mathfrak m_R S = \mathfrak m_S$, the isomorphism
$\operatorname{Ext}^n_S(k_S, k_S) \cong \operatorname{Ext}^n_S(S \otimes_R k_R, k_S)$ induced by
$S \otimes_R k_R \cong k_S$. -/
noncomputable def extResidueFieldPrecompLinearEquiv
    (hm : (maximalIdeal R).map f = maximalIdeal S) (n : ℕ) :
    Ext.{u} (ModuleCat.of S (ResidueField S)) (ModuleCat.of S (ResidueField S)) n ≃ₗ[S]
      Ext.{u} ((ModuleCat.extendScalars f).obj (ModuleCat.of R (ResidueField R)))
        (ModuleCat.of S (ResidueField S)) n :=
  (((linearExtFunctor S (ModuleCat.{u} S) n).mapIso (extendScalarsResidueFieldIso f hm).op).app
    (ModuleCat.of S (ResidueField S))).toLinearEquiv

/-- For a local homomorphism `f : R →+* S` surjective on residue fields, the isomorphism
$\operatorname{Ext}^n_R(k_R, k_S) \cong \operatorname{Ext}^n_R(k_R, k_R)$ induced by
$k_S \cong k_R$. -/
noncomputable def extResidueFieldPostcompLinearEquiv
    (hk : Function.Surjective (ResidueField.map f)) (n : ℕ) :
    Ext.{u} (ModuleCat.of R (ResidueField R))
        ((ModuleCat.restrictScalars f).obj (ModuleCat.of S (ResidueField S))) n ≃ₗ[R]
      Ext.{u} (ModuleCat.of R (ResidueField R)) (ModuleCat.of R (ResidueField R)) n :=
  ((linearExtFunctorObj R (ModuleCat.of R (ResidueField R)) n).mapIso
    (restrictScalarsResidueFieldIso f hk)).toLinearEquiv

/-- For a flat local homomorphism `f : R →+* S` with $\mathfrak m_R S = \mathfrak m_S$ and
surjective on residue fields, the isomorphism
$\operatorname{Ext}^n_S(k_S, k_S) \cong \operatorname{Ext}^n_R(k_R, k_R)$ of flat base change. -/
noncomputable def extResidueFieldAddEquiv (hf : f.Flat)
    (hm : (maximalIdeal R).map f = maximalIdeal S)
    (hk : Function.Surjective (ResidueField.map f)) (n : ℕ) :
    Ext.{u} (ModuleCat.of S (ResidueField S)) (ModuleCat.of S (ResidueField S)) n ≃+
      Ext.{u} (ModuleCat.of R (ResidueField R)) (ModuleCat.of R (ResidueField R)) n :=
  ((extResidueFieldPrecompLinearEquiv f hm n).toAddEquiv.trans
    (ModuleCat.extendScalarsExtAddEquiv f hf _ _ n)).trans
    (extResidueFieldPostcompLinearEquiv f hk n).toAddEquiv

/-- The isomorphism `extResidueFieldAddEquiv` is semilinear along `f`. -/
theorem extResidueFieldAddEquiv_smul (hf : f.Flat)
    (hm : (maximalIdeal R).map f = maximalIdeal S)
    (hk : Function.Surjective (ResidueField.map f)) (n : ℕ) (r : R)
    (x : Ext.{u} (ModuleCat.of S (ResidueField S)) (ModuleCat.of S (ResidueField S)) n) :
    extResidueFieldAddEquiv f hf hm hk n (f r • x) =
      r • extResidueFieldAddEquiv f hf hm hk n x :=
  (congrArg (fun y ↦ extResidueFieldPostcompLinearEquiv f hk n
      (ModuleCat.extendScalarsExtAddEquiv f hf _ _ n y))
    ((extResidueFieldPrecompLinearEquiv f hm n).map_smul (f r) x)).trans
    ((congrArg (extResidueFieldPostcompLinearEquiv f hk n)
      (ModuleCat.extendScalarsExtAddEquiv_smul f hf _ _ n r _)).trans
      ((extResidueFieldPostcompLinearEquiv f hk n).map_smul r _))

/-- The Betti numbers of the residue field do not change along a flat local homomorphism
`f : R →+* S` with $\mathfrak m_R S = \mathfrak m_S$ that is surjective on residue fields. -/
theorem bettiNumber_residueField_eq_of_flat (hf : f.Flat)
    (hm : (maximalIdeal R).map f = maximalIdeal S)
    (hk : Function.Surjective (ResidueField.map f)) (n : ℕ) :
    bettiNumber S (ResidueField S) n = bettiNumber R (ResidueField R) n := by
  have hsurj : Function.Surjective (Ideal.Quotient.mk (maximalIdeal S) ∘ f) := by
    intro y
    obtain ⟨x, rfl⟩ := hk y
    obtain ⟨r, rfl⟩ := residue_surjective x
    exact ⟨r, (ResidueField.map_residue f r).symm⟩
  exact congrArg ENat.toNat (Module.length_eq_of_addEquiv_of_surjective f (maximalIdeal S) hsurj
    (smul_ext_residueField_eq_zero _ n) (extResidueFieldAddEquiv f hf hm hk n)
    (extResidueFieldAddEquiv_smul f hf hm hk n))

/-- The Poincaré series of the residue field is invariant under isomorphisms of local rings. -/
theorem poincareSeries_residueField_eq_of_bijective {A B : Type u} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] (φ : A →+* B) (hφ : Function.Bijective φ) :
    poincareSeries B (ResidueField B) = poincareSeries A (ResidueField A) := by
  have : IsLocalHom φ := IsLocalHom.of_surjective φ hφ.2
  have hm : (maximalIdeal A).map φ = maximalIdeal B :=
    eq_maximalIdeal ((Ideal.isMaximal_map_iff_of_bijective φ hφ).mpr inferInstance)
  have hk : Function.Surjective (ResidueField.map φ) := fun y ↦ by
    obtain ⟨r, rfl⟩ := residue_surjective y
    obtain ⟨a, rfl⟩ := hφ.2 r
    exact ⟨residue _ a, ResidueField.map_residue _ a⟩
  exact PowerSeries.ext fun n ↦ by
    rw [coeff_poincareSeries, coeff_poincareSeries,
      bettiNumber_residueField_eq_of_flat φ (RingHom.Flat.of_bijective hφ) hm hk n]

end IsLocalRing

namespace AdicCompletion

open IsLocalRing

variable (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

instance : IsLocalHom (algebraMap R (AdicCompletion (maximalIdeal R) R)) :=
  ((local_hom_TFAE (algebraMap R (AdicCompletion (maximalIdeal R) R))).out 1 3).mpr
    AdicCompletion.maximalIdeal_eq_map.ge

/-- A Noetherian local ring and its completion have the same residue field. -/
theorem residueFieldMap_algebraMap_surjective : Function.Surjective
    (ResidueField.map (algebraMap R (AdicCompletion (maximalIdeal R) R))) := by
  intro y
  obtain ⟨x, rfl⟩ := residue_surjective y
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ (maximalIdeal R) x)
  refine ⟨residue R r, ?_⟩
  rw [ResidueField.map_residue]
  refine Ideal.Quotient.eq.mpr ?_
  rw [AdicCompletion.maximalIdeal_eq_map,
    ← AdicCompletion.ker_evalOneₐ_eq_map _ (maximalIdeal R).fg_of_isNoetherianRing,
    RingHom.mem_ker, map_sub]
  exact sub_eq_zero.mpr hr

end AdicCompletion

namespace IsLocalRing

variable (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- The Betti numbers of the residue field of a Noetherian local ring $R$ are those of its
completion: $\beta_n^{\widehat R}(k) = \beta_n^R(k)$ ([Avr98, Remark 7.1.2]). -/
theorem bettiNumber_adicCompletion (n : ℕ) :
    bettiNumber (AdicCompletion (maximalIdeal R) R)
        (ResidueField (AdicCompletion (maximalIdeal R) R)) n =
      bettiNumber R (ResidueField R) n :=
  bettiNumber_residueField_eq_of_flat _
    ((RingHom.flat_algebraMap_iff).mpr inferInstance)
    AdicCompletion.maximalIdeal_eq_map.symm
    (AdicCompletion.residueFieldMap_algebraMap_surjective R) n

/-- The Poincaré series of the residue field of a Noetherian local ring is that of its
completion: $P^{\widehat R}_k(t) = P^R_k(t)$ ([Avr98, Remark 7.1.2]). -/
theorem poincareSeries_adicCompletion :
    poincareSeries (AdicCompletion (maximalIdeal R) R)
        (ResidueField (AdicCompletion (maximalIdeal R) R)) =
      poincareSeries R (ResidueField R) :=
  PowerSeries.ext fun n ↦ by
    rw [coeff_poincareSeries, coeff_poincareSeries, bettiNumber_adicCompletion]

end IsLocalRing
