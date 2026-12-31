/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/FibrewiseCriterionEssFPBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroCriterion
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriterionVariant.TorVanishing

/-!
# The local criteria for flatness and `ULift`

The hypotheses of the local criteria for flatness hold for an algebra `R → S` and an `S`-module `M`
if and only if they hold for `ULift R → ULift S` and `ULift M`. A proof of a criterion may therefore
assume that `R`, `S` and `M` lie in one universe.

## Main results

* `Module.Flat.quotient_smul_top_of_surjective`: descent of the flatness of a fibre along a
  surjection `T → S`.
* `Module.FinitePresentation.ulift`: `ULift M` is finitely presented over `ULift S`.
* `IsLocalRing.mem_maximalIdeal_smul_top_ulift_iff`: the submodule `𝔪M` of `ULift M`.
-/

public section

universe u v w a b c

open TensorProduct IsLocalRing

namespace Module

/-- Let `T → S` be surjective with kernel in the ideal `J`, and let `M` be an `S`-module. If `M/JM`
is flat over `S/JS`, then it is flat over `T/J`. -/
theorem Flat.quotient_smul_top_of_surjective {T S M : Type*} [CommRing T] [CommRing S]
    [Algebra T S] [AddCommGroup M] [Module T M] [Module S M] [IsScalarTower T S M]
    (hTS : Function.Surjective (algebraMap T S)) (J : Ideal T)
    (hJ : RingHom.ker (algebraMap T S) ≤ J)
    [Module.Flat (S ⧸ J.map (algebraMap T S))
      (M ⧸ J.map (algebraMap T S) • (⊤ : Submodule S M))] :
    Module.Flat (T ⧸ J) (M ⧸ J • (⊤ : Submodule T M)) := by
  set J' := J.map (algebraMap T S)
  let X := M ⧸ J' • (⊤ : Submodule S M)
  let : Algebra (T ⧸ J) (S ⧸ J') := Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  have : IsScalarTower T (T ⧸ J) (S ⧸ J') := .of_algebraMap_eq fun _ ↦ rfl
  let : Module (T ⧸ J) X := Module.compHom X (algebraMap (T ⧸ J) (S ⧸ J'))
  have : IsScalarTower (T ⧸ J) (S ⧸ J') X := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower T (S ⧸ J') X := .to₁₃₄ T S (S ⧸ J') X
  have : IsScalarTower T (T ⧸ J) X := .to₁₂₄ T (T ⧸ J) (S ⧸ J') X
  -- `T ⧸ J → S ⧸ J'` is bijective
  have h : Function.Bijective (Algebra.linearMap (T ⧸ J) (S ⧸ J')) := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
      have ht : t ∈ J'.comap (algebraMap T S) :=
        (Ideal.Quotient.eq_zero_iff_mem (I := J')).mp hx
      rw [Ideal.comap_map_of_surjective _ hTS, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hJ] at ht
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ht
    · obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨t, rfl⟩ := hTS s
      exact ⟨Ideal.Quotient.mk J t, rfl⟩
  have : Module.Flat (T ⧸ J) (S ⧸ J') := .of_linearEquiv (LinearEquiv.ofBijective _ h).symm
  have : Module.Flat (T ⧸ J) X := .trans (T ⧸ J) (S ⧸ J') X
  have hsub : J • (⊤ : Submodule T M) = (J' • (⊤ : Submodule S M)).restrictScalars T := by
    rw [Ideal.smul_restrictScalars, Submodule.restrictScalars_top]
  let e : (M ⧸ J • (⊤ : Submodule T M)) ≃ₗ[T] X :=
    (Submodule.quotEquivOfEq _ _ hsub).trans (Submodule.Quotient.restrictScalarsEquiv T _)
  exact .of_linearEquiv (e.extendScalarsOfSurjective Ideal.Quotient.mk_surjective)

/-- A finitely presented `S`-module is finitely presented over `ULift S`. -/
theorem FinitePresentation.ulift (S : Type v) (M : Type w) [CommRing S] [AddCommGroup M]
    [Module S M] [Module.FinitePresentation S M] :
    Module.FinitePresentation (ULift.{b} S) (ULift.{c} M) := by
  let : Algebra (ULift.{b} S) S := ULift.algebra' S S
  have : Module.FinitePresentation (ULift.{b} S) S :=
    .of_equiv ({ ULift.ringEquiv with map_smul' := fun _ _ ↦ rfl } : ULift.{b} S ≃ₗ[ULift.{b} S] S)
  have : Module.FinitePresentation S (ULift.{c} M) := .of_equiv ULift.moduleEquiv.symm
  exact .trans (ULift.{b} S) (ULift.{c} M) S

/-- An `R`-module that is flat over `R` is flat over `ULift R`. -/
theorem Flat.ulift_ulift (R : Type u) (M : Type w) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Flat R M] : Module.Flat (ULift.{a} R) (ULift.{c} M) := by
  let : Algebra (ULift.{a} R) R := ULift.algebra' R R
  have : Module.Flat (ULift.{a} R) R := .of_linearEquiv
    ({ ULift.ringEquiv with map_smul' := fun _ _ ↦ rfl } : ULift.{a} R ≃ₗ[ULift.{a} R] R).symm
  have : Module.Flat R (ULift.{c} M) := .of_linearEquiv ULift.moduleEquiv
  exact .trans (ULift.{a} R) R (ULift.{c} M)

section Ideal

variable {R : Type u} {M : Type w} [CommRing R] [AddCommGroup M] [Module R M] (I : Ideal R)

/-- If `M/IM` is flat over `R/I`, then the same holds for `ULift M` over `ULift R`. -/
theorem Flat.ulift_quotient_smul_top [h : Module.Flat (R ⧸ I) (M ⧸ I • (⊤ : Submodule R M))] :
    Module.Flat (ULift.{a} R ⧸ I.map (algebraMap R (ULift.{a} R)))
      (ULift.{c} M ⧸ I.map (algebraMap R (ULift.{a} R)) •
        (⊤ : Submodule (ULift.{a} R) (ULift.{c} M))) := by
  let : Algebra (ULift.{a} R) R := ULift.algebra' R R
  have hI : (I.map (algebraMap R (ULift.{a} R))).map (algebraMap (ULift.{a} R) R) = I := by
    rw [Ideal.map_map]
    exact Ideal.map_id I
  have : Module.Flat (R ⧸ I) (ULift.{c} M ⧸ I • (⊤ : Submodule R (ULift.{c} M))) := by
    rw [Module.flat_quotient_smul_top_iff_tensorProduct] at h ⊢
    exact .of_linearEquiv
      (AlgebraTensorModule.congr (LinearEquiv.refl (R ⧸ I) (R ⧸ I)) ULift.moduleEquiv)
  rw [← hI] at this
  refine Flat.quotient_smul_top_of_surjective (fun r ↦ ⟨ULift.up r, rfl⟩) _ fun x hx ↦ ?_
  rw [show x = 0 from ULift.down_injective hx]
  exact zero_mem _

/-- If `I ⊗ M → R ⊗ M` is injective, then the same holds for `ULift M` over `ULift R`. -/
theorem _root_.Ideal.rTensor_subtype_map_ulift_injective
    (h : Function.Injective (I.subtype.rTensor M)) :
    Function.Injective ((I.map (algebraMap R (ULift.{a} R))).subtype.rTensor (ULift.{c} M)) := by
  refine I.rTensor_subtype_map_injective (ULift.{a} R) (ULift.{c} M) ?_
  let e : ULift.{c} M ≃ₗ[R] M := ULift.moduleEquiv
  refine .of_comp (f := e.toLinearMap.lTensor R) ?_
  rw [← LinearMap.coe_comp, ← LinearMap.rTensor_comp_lTensor_comm]
  exact h.comp (e.lTensor I).injective

end Ideal

end Module

namespace IsLocalRing

variable (R : Type u) {S : Type v} {M : Type w} [CommRing R] [IsLocalRing R]

/-- `ULift R` is a local ring if `R` is. -/
theorem ulift : IsLocalRing (ULift.{a} R) :=
  (ULift.ringEquiv : ULift.{a} R ≃+* R).symm.isLocalRing

variable {R}

omit [IsLocalRing R] in
/-- `ULift R → ULift S` is a local homomorphism if `R → S` is. -/
theorem isLocalHom_algebraMap_ulift [CommRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] :
    letI : Algebra (ULift.{a} R) (ULift.{b} S) := ULift.algebra' R (ULift.{b} S)
    IsLocalHom (algebraMap (ULift.{a} R) (ULift.{b} S)) := by
  let : Algebra (ULift.{a} R) (ULift.{b} S) := ULift.algebra' R (ULift.{b} S)
  refine ⟨fun r hr ↦ ?_⟩
  have h : IsUnit (algebraMap R S r.down) :=
    hr.map (ULift.ringEquiv : ULift.{b} S ≃+* S)
  exact (isUnit_of_map_unit _ _ h).map (ULift.ringEquiv : ULift.{a} R ≃+* R).symm

/-- An element of `ULift M` lies in `𝔪(ULift M)`, for `𝔪` the maximal ideal of `ULift R`, if and
only if the element of `M` lies in `𝔪M`. -/
theorem mem_maximalIdeal_smul_top_ulift_iff [AddCommGroup M] [Module R M]
    [IsLocalRing (ULift.{a} R)] {m : ULift.{c} M} :
    m ∈ maximalIdeal (ULift.{a} R) • (⊤ : Submodule (ULift.{a} R) (ULift.{c} M)) ↔
      m.down ∈ maximalIdeal R • (⊤ : Submodule R M) := by
  let e : ULift.{c} M ≃ₗ[R] M := ULift.moduleEquiv
  have h : maximalIdeal R • (⊤ : Submodule R M) =
      (maximalIdeal R • (⊤ : Submodule R (ULift.{c} M))).map e.toLinearMap := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
  rw [← map_maximalIdeal_of_surjective (algebraMap R (ULift.{a} R)) (fun r ↦ ⟨r.down, rfl⟩),
    Module.Flat.mem_map_smul_top_iff, h]
  exact ⟨Submodule.mem_map_of_mem, fun ⟨_, hx, h⟩ ↦ e.injective h ▸ hx⟩

end IsLocalRing
