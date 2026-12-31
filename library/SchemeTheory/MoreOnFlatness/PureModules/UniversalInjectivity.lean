/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/PureModules/UniversalInjectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.MittagLeffler

/-!
# Universal injectivity of localization at the regular elements of the closed fibre

Let `R` be a local ring with maximal ideal `𝔪`, `S` an `R`-algebra with `S / 𝔪 S` Noetherian
and `N` an `S`-module, projective over `R`, with `N / 𝔪 N` finite over `S / 𝔪 S`.

## Main results

* `DCAG.UniversalInjectivity.universallyInjective_lsmul_of_mem_nonZeroSMulDivisors_quotient`:
  multiplication on `N` by an element of `S` that is regular on `N / 𝔪 N` is universally injective
  over `R`.
* `DCAG.UniversalInjectivity.universallyInjective_localizedModule_mkLinearMap`: so is the map from
  `N` to its localization at these elements.

## References

* [Stacks Project, Tag 05FR](https://stacks.math.columbia.edu/tag/05FR)
-/

@[expose] public section

namespace DCAG.UniversalInjectivity

universe u v w

/-- Multiplication on `N` by an element of `S` that is regular on `N / 𝔪 N` is universally injective
over the local ring `R`. -/
@[stacks 05FR "elementwise_universal_injectivity"]
theorem universallyInjective_lsmul_of_mem_nonZeroSMulDivisors_quotient
    {R : Type u} {S : Type v} {N : Type w}
    [CommRing R] [CommRing S] [IsLocalRing R] [Algebra R S]
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [IsNoetherianRing
      (S ⧸ Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R))]
    [Module.Finite
      (S ⧸ Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R))
      (N ⧸ (Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) •
        (⊤ : Submodule S N)))]
    [Module.Projective R N]
    {s : S}
    (hs : s ∈ nonZeroSMulDivisors S
      (N ⧸ (Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) •
        (⊤ : Submodule S N)))) :
    UniversallyInjective ((LinearMap.lsmul S N s).restrictScalars R) := by
  have hu : Function.Injective
      ((IsLocalRing.maximalIdeal R • (⊤ : Submodule R N)).mapQ
        (IsLocalRing.maximalIdeal R • (⊤ : Submodule R N))
        ((LinearMap.lsmul S N s).restrictScalars R)
        (Submodule.smul_top_le_comap_smul_top _ _)) := by
    let p : Submodule R N := IsLocalRing.maximalIdeal R • (⊤ : Submodule R N)
    let q : Submodule S N := Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) •
      (⊤ : Submodule S N)
    let e : (N ⧸ p) ≃ₗ[R] (N ⧸ q) :=
      Submodule.quotEquivOfEq _ _ (by
        dsimp [p, q]
        rw [Ideal.smul_restrictScalars, Submodule.restrictScalars_top]) ≪≫ₗ
        Submodule.Quotient.restrictScalarsEquiv R _
    have hcomm : ∀ x, e (Submodule.mapQ p p ((LinearMap.lsmul S N s).restrictScalars R)
        (Submodule.smul_top_le_comap_smul_top _ _) x) = s • e x := by
      intro x
      obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rfl
    intro x y hxy
    refine e.injective (sub_eq_zero.mp (hs _ ?_))
    change s • (e x - e y) = 0
    rw [smul_sub, ← hcomm, ← hcomm, hxy, sub_self]
  rcases subsingleton_or_nontrivial N with hN | hN
  · intro Q _ _
    exact Function.injective_of_subsingleton _
  · have _ : Module.Free R N := Module.free_of_projective_of_isLocalRing
    have _ : Small.{w} R := small_of_injective (smul_left_injective' (M := R) (α := N))
    exact Module.Flat.rTensor_injective_of_projective_of_injective_mapQ_maximalIdeal _ hu

/-- The map from `N` to its localization at the elements of `S` that are regular on `N / 𝔪 N` is
universally injective over the local ring `R`. -/
@[stacks 05FR "localization_universal_injectivity"]
theorem universallyInjective_localizedModule_mkLinearMap
    {R : Type u} {S : Type v} {N : Type (max v w)} [CommRing R] [CommRing S] [IsLocalRing R]
    [Algebra R S] [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [Module.Projective R N]
    [IsNoetherianRing
      (S ⧸ Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R))]
    [Module.Finite
      (S ⧸ Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R))
      (N ⧸ (Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) •
        (⊤ : Submodule S N)))] :
    UniversallyInjective
      ((LocalizedModule.mkLinearMap
        (nonZeroSMulDivisors S
          (N ⧸ (Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) •
            (⊤ : Submodule S N)))) N).restrictScalars R) := by
  intro Q _ _
  let T := nonZeroSMulDivisors S
    (N ⧸ (Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) • (⊤ : Submodule S N)))
  change Function.Injective
    (TensorProduct.AlgebraTensorModule.rTensor R Q (LocalizedModule.mkLinearMap T N))
  refine (IsLocalizedModule.injective_iff_isRegular T _).2 fun s => ?_
  change Function.Injective (fun x : TensorProduct R N Q ↦ (s : S) • x)
  convert (universallyInjective_lsmul_of_mem_nonZeroSMulDivisors_quotient s.property) Q using 1
  ext n
  rfl

end DCAG.UniversalInjectivity
