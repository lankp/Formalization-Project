/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/IsDualizingComplexModels.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelEquivalence
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategoryModel
public import Preliminaries.MoreOnAlgebra.Dualizing.Complex

/-!
# Dualizing complexes in two derived categories of the same ring

Mathlib's `HasDerivedCategory` is the choice of a localization, and two choices give equivalent
categories `D(A)`. The equivalence and its inverse preserve dualizing complexes, because the
definition `Dualizing.IsDualizingComplex` ([Stacks, Tag 0A7B]) uses only complexes up to isomorphism
in `D(A)` and cohomology.

## Main results

* `DCAG.InjectiveDimension.hasInjectiveAmplitude_modelEquiv_iff`,
  `DCAG.InjectiveDimension.hasFiniteInjectiveDimension_modelEquiv_iff`: the same for the injective
  amplitude and for finite injective dimension.
* `Dualizing.isDualizingComplex_modelEquiv_iff`: the equivalence preserves and reflects dualizing
  complexes.
* `Dualizing.exists_isDualizingComplex_iff_of_models`: the existence of a dualizing complex does not
  depend on the choice.

## References

* [Stacks Project, Tag 0A7B](https://stacks.math.columbia.edu/tag/0A7B)
* [Stacks Project, Tag 0A5S](https://stacks.math.columbia.edu/tag/0A5S)
-/

@[expose] public section

open CategoryTheory DCAG.DerivedModel
open DCAG.Perfect (derivedEquivalence)

universe u v w z

namespace DCAG.InjectiveDimension

variable {C : Type u} [Category.{v} C] [Abelian C]
  (h₁ : HasDerivedCategory.{w} C) (h₂ : HasDerivedCategory.{z} C)

/-- The equivalence preserves and reflects the property to be represented by a complex `I`. -/
private theorem nonempty_iso_Q_modelEquiv_iff (K : @DerivedCategory C _ _ h₁)
    (I : CochainComplex C ℤ) :
    Nonempty ((derivedEquivalence h₁ h₂).functor.obj K ≅ @DerivedCategory.Q C _ _ h₂ |>.obj I) ↔
      Nonempty (K ≅ @DerivedCategory.Q C _ _ h₁ |>.obj I) :=
  ⟨fun ⟨e⟩ ↦ ⟨(derivedEquivalence h₁ h₂).fullyFaithfulFunctor.preimageIso
      (e ≪≫ ((modelCompQIso h₁ h₂).app I).symm)⟩,
    fun ⟨e⟩ ↦ ⟨(derivedEquivalence h₁ h₂).functor.mapIso e ≪≫ (modelCompQIso h₁ h₂).app I⟩⟩

/-- The equivalence of two derived categories of `C` preserves and reflects injective amplitude in
`[a, b]`. -/
theorem hasInjectiveAmplitude_modelEquiv_iff (K : @DerivedCategory C _ _ h₁) (a b : ℤ) :
    @HasInjectiveAmplitude C _ _ h₂ ((derivedEquivalence h₁ h₂).functor.obj K) a b ↔
      @HasInjectiveAmplitude C _ _ h₁ K a b := by
  simp only [HasInjectiveAmplitude, nonempty_iso_Q_modelEquiv_iff]

/-- The equivalence of two derived categories of `C` preserves and reflects finite injective
dimension. -/
theorem hasFiniteInjectiveDimension_modelEquiv_iff (K : @DerivedCategory C _ _ h₁) :
    @HasFiniteInjectiveDimension C _ _ h₂ ((derivedEquivalence h₁ h₂).functor.obj K) ↔
      @HasFiniteInjectiveDimension C _ _ h₁ K := by
  simp only [HasFiniteInjectiveDimension, hasInjectiveAmplitude_modelEquiv_iff]

end DCAG.InjectiveDimension

namespace Dualizing

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
  (h₁ : HasDerivedCategory.{w} (ModuleCat.{v} A)) (h₂ : HasDerivedCategory.{z} (ModuleCat.{v} A))

/-- The equivalence of two derived categories of `A`-modules preserves and reflects dualizing
complexes. -/
theorem isDualizingComplex_modelEquiv_iff (K : @DerivedCategory (ModuleCat.{v} A) _ _ h₁) :
    @IsDualizingComplex A _ _ h₂ ((derivedEquivalence h₁ h₂).functor.obj K) ↔
      @IsDualizingComplex A _ _ h₁ K := by
  let e (i : ℤ) : (@DerivedCategory.homologyFunctor (ModuleCat.{v} A) _ _ h₂ i).obj
      ((derivedEquivalence h₁ h₂).functor.obj K) ≃ₗ[A]
        (@DerivedCategory.homologyFunctor (ModuleCat.{v} A) _ _ h₁ i).obj K :=
    ((modelHomologyFunctorIso h₁ h₂ i).app K).toLinearEquiv
  have hQ (I : CochainComplex (ModuleCat.{v} A) ℤ) :
      Nonempty ((@DerivedCategory.Q (ModuleCat.{v} A) _ _ h₂).obj I ≅
          (derivedEquivalence h₁ h₂).functor.obj K) ↔
        Nonempty ((@DerivedCategory.Q (ModuleCat.{v} A) _ _ h₁).obj I ≅ K) := by
    rw [Iso.nonempty_iso_symm, DCAG.InjectiveDimension.nonempty_iso_Q_modelEquiv_iff,
      Iso.nonempty_iso_symm]
  have hI := DCAG.InjectiveDimension.hasFiniteInjectiveDimension_modelEquiv_iff h₁ h₂ K
  refine ⟨fun hK ↦ ?_, fun hK ↦ ?_⟩
  · exact @IsDualizingComplex.mk A _ _ h₁ K
      (hI.mp (@IsDualizingComplex.finiteInjectiveDimension A _ _ h₂ _ hK))
      (fun i ↦ have := @IsDualizingComplex.finiteCohomology A _ _ h₂ _ hK i
        Module.Finite.equiv (e i))
      (fun I h ↦ @IsDualizingComplex.homothetyQuasiIso A _ _ h₂ _ hK I ((hQ I).mpr h))
  · exact @IsDualizingComplex.mk A _ _ h₂ _
      (hI.mpr (@IsDualizingComplex.finiteInjectiveDimension A _ _ h₁ _ hK))
      (fun i ↦ have := @IsDualizingComplex.finiteCohomology A _ _ h₁ _ hK i
        Module.Finite.equiv (e i).symm)
      (fun I h ↦ @IsDualizingComplex.homothetyQuasiIso A _ _ h₁ _ hK I ((hQ I).mp h))

/-- If one derived category of `A`-modules contains a dualizing complex, so does every other. -/
theorem exists_isDualizingComplex_iff_of_models :
    (∃ K : @DerivedCategory (ModuleCat.{v} A) _ _ h₁, @IsDualizingComplex A _ _ h₁ K) ↔
      ∃ K : @DerivedCategory (ModuleCat.{v} A) _ _ h₂, @IsDualizingComplex A _ _ h₂ K :=
  ⟨fun ⟨K, hK⟩ ↦ ⟨(derivedEquivalence h₁ h₂).functor.obj K,
      (isDualizingComplex_modelEquiv_iff h₁ h₂ K).mpr hK⟩,
    fun ⟨K, hK⟩ ↦ ⟨(derivedEquivalence h₂ h₁).functor.obj K,
      (isDualizingComplex_modelEquiv_iff h₂ h₁ K).mpr hK⟩⟩

end Dualizing
