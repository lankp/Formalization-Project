/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Examples.NonSmoothCubic
import Mathlib.RingTheory.DualNumber
import StacksFrontier.RingTheory.RegularLocalRing.Basic

/-!
# Perfect kernels over a field and over the dual numbers

Let `k` be a field.  The kernel of the identity functor over `Spec k` is perfect, and
`Spec k ⟶ Spec k` is smooth.  Over `Y = Spec k[ε]`, with `ε² = 0`, a scheme finite over `k` which is
not regular, the kernel of the identity functor is not perfect, and `Perf(Y) ≠ Dᵇ_coh(Y)`.

## Main results

* `FourierMukai.Examples.isSmoothHom_and_perf_diagKernel_id`: the identity of `Spec k`, where
  the three conditions of [GL26b, Theorem 1.1] hold.
* `FourierMukai.Examples.not_isRegularSpace_dualNumber`: `Spec k[ε]` is not regular.
* `FourierMukai.Examples.perf_ne_dbCoh_dualNumber`: `Perf ≠ Dᵇ_coh` on `Spec k[ε]`
  ([GL26b, Lemma 5.6]).
* `FourierMukai.Examples.not_perf_diagKernel_dualNumber`: the kernel of the identity functor of
  `Spec k[ε]` is not perfect ([GL26b, Lemma 5.8]).

## References

* [GL26b, Section 5]
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open FourierMukai.AlgebraicSpace FourierMukai.Invariance
open scoped DualNumber

universe u

/-- The dual numbers over a field are not a regular ring: `ε` is nilpotent and not zero. -/
theorem DualNumber.not_isRegularRing (k : Type u) [Field k] : ¬ IsRegularRing k[ε] := by
  intro h
  have := IsRegularLocalRing.of_isRegularRing_of_isLocalRing k[ε]
  have := IsRegularLocalRing.isDomain k[ε]
  have h₀ : (DualNumber.eps : k[ε]) = 0 := mul_self_eq_zero.1 DualNumber.eps_mul_eps
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h₀ : (1 : k) = 0)

namespace FourierMukai.Examples

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {k : Type u} [Field k] (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S)

/-- The structure morphism `Spec k[ε] ⟶ Spec k`. -/
abbrev dualNumberHom (k : Type u) [Field k] : Spec (.of k[ε]) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k k[ε]))

instance (k : Type u) [Field k] : IsFinite (dualNumberHom k) := by
  have : Module.Finite k k[ε] := inferInstanceAs (Module.Finite k (k × k))
  exact (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 this)

/-- `Spec k[ε]` is not regular. -/
theorem not_isRegularSpace_dualNumber :
    ¬ IsRegularSpace (Space.yonedaSpace B S hS (overFieldObject hS hk σ (dualNumberHom k))) := by
  intro h
  have : IsRegular (Spec (.of k[ε])) :=
    (exists_atlas_iff_forall_etale B S hS
      (Space.yonedaSpace B S hS (overFieldObject hS hk σ (dualNumberHom k))).1 _
      (Space.yonedaSpace B S hS (overFieldObject hS hk σ (dualNumberHom k))).2).1 h
      (overFieldObject hS hk σ (dualNumberHom k)) (𝟙 _)
      ((isEtale_iff_presheaf_of_yoneda B S hS _).1 (isEtale_of_isIso B S hS _))
  have := (isRegular_iff_isRegularRing_appTop _).1 this
  exact DualNumber.not_isRegularRing k
    (IsRegularRing.of_ringEquiv (Scheme.ΓSpecIso (.of k[ε])).commRingCatIsoToRingEquiv)

/-- On `Y = Spec k[ε]` not every bounded coherent object is perfect. -/
theorem perf_ne_dbCoh_dualNumber :
    Perf (Space.yonedaSpace B S hS (overFieldObject hS hk σ (dualNumberHom k))) ≠ DbCoh _ :=
  (Perfectness.isRegularSpace_iff_perf_eq_dbCoh
    (BaseChange.isNoetherianSpace_of_isProperHom B.contains_terminal
      (overFieldHom hS hk σ (dualNumberHom k))
      (BaseChange.isNoetherianSpace_space B.contains_terminal (AlgebraicSpace.tautological hS hk σ))
      (isProperHom_overFieldHom hk σ _))).not.1 (not_isRegularSpace_dualNumber hk σ)

/-- For `Y = Spec k[ε]`, the kernel of the identity functor of `Dᵇ_coh(Y)` is not perfect: it is a
Fourier–Mukai kernel over the regular base `Spec k`, and `Y` is not regular. -/
theorem not_perf_diagKernel_dualNumber :
    ¬ Perf _ (IntegralTransform.diagKernel (overFieldHom hS hk σ (dualNumberHom k))) := by
  have hT : IsNoetherianSpace B.contains_terminal (AlgebraicSpace.fieldSpace hS hk σ) :=
    BaseChange.isNoetherianSpace_space B.contains_terminal (AlgebraicSpace.tautological hS hk σ)
  have het : IsEtale B S hS (AlgebraicSpace.tautological hS hk σ).hom.hom :=
    isEtale_of_isIso B S hS (𝟙 (AlgebraicSpace.fieldSpace hS hk σ).1)
  have hreg : IsRegularSpace (AlgebraicSpace.fieldSpace hS hk σ) :=
    AlgebraicSpace.isRegularSpace_of_isSmoothHom (AlgebraicSpace.tautological hS hk σ).hom
      (isSmooth_of_isEtale B S hS (AlgebraicSpace.fieldSpace hS hk σ).2 het)
  exact not_perf_of_not_isRegularSpace hT hreg (isProperHom_overFieldHom hk σ _)
    (isFlatHom_overFieldHom hk σ _) (isProperHom_overFieldHom hk σ _)
    (.diagKernel hT (isProperHom_overFieldHom hk σ _)) (not_isRegularSpace_dualNumber hk σ)

/-- For the identity of `Spec k`, the three conditions of [GL26b, Theorem 1.1] hold: it is smooth,
and the kernel of the identity functor is a perfect Fourier–Mukai kernel. -/
theorem isSmoothHom_and_perf_diagKernel_id :
    let f := overFieldHom hS hk σ (𝟙 (Spec (.of k)))
    Invariance.IsFourierMukaiKernel f f (IntegralTransform.diagKernel f) ∧ IsSmoothHom f ∧
      Perf _ (IntegralTransform.diagKernel f) := by
  have hT : IsNoetherianSpace B.contains_terminal (AlgebraicSpace.fieldSpace hS hk σ) :=
    BaseChange.isNoetherianSpace_space B.contains_terminal (AlgebraicSpace.tautological hS hk σ)
  have hf := isProperHom_overFieldHom (hS := hS) hk σ (𝟙 (Spec (.of k)))
  have hfl := isFlatHom_overFieldHom (hS := hS) hk σ (𝟙 (Spec (.of k)))
  have hK := IsFourierMukaiKernel.diagKernel hT hf
  have hsm : IsSmoothHom (overFieldHom hS hk σ (𝟙 (Spec (.of k)))) :=
    (isSmoothHom_overFieldHom_iff hk σ _).2 inferInstance
  exact ⟨hK, hsm, (isSmoothHom_iff_perf hT hf hfl hf hfl hK).1 hsm⟩

end FourierMukai.Examples
