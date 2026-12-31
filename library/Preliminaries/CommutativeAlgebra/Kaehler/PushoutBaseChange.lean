/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Kaehler/PushoutBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Differentials of a formally étale algebra over a pushout

## Main definitions

* `KaehlerDifferential.tensorKaehlerEquivOfFormallyEtalePushout`: let `C` be formally étale over
  `A ⊗[R] B`. Then `C ⊗[A] Ω[A⁄R] ≃ Ω[C⁄B]`, `1 ⊗ d a ↦ d a`.

## Main results

* `KaehlerDifferential.isBaseChange_map_of_isPushout`: for a pushout `T = A ⊗[R] B`, `Ω[T⁄B]` is the
  base change of `Ω[A⁄R]` along `A → T`.

## References

* [Stacks Project, Tag 00RV](https://stacks.math.columbia.edu/tag/00RV)
* [Stacks Project, Tag 01V0](https://stacks.math.columbia.edu/tag/01V0)
-/

@[expose] public section

open scoped TensorProduct

namespace KaehlerDifferential

variable (R A B T C : Type*) [CommRing R] [CommRing A] [CommRing B] [CommRing T] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R T] [Algebra A T] [Algebra B T]
  [IsScalarTower R A T] [IsScalarTower R B T]

/-- For a pushout `T = A ⊗[R] B`, the module `Ω[T⁄B]` is the base change of `Ω[A⁄R]` along
`A → T`. -/
theorem isBaseChange_map_of_isPushout [Algebra.IsPushout R B A T] :
    IsBaseChange T (KaehlerDifferential.map R B A T) := by
  refine IsBaseChange.of_equiv (KaehlerDifferential.tensorKaehlerEquiv R B A T) ?_
  have he : (KaehlerDifferential.tensorKaehlerEquiv R B A T).toLinearMap.restrictScalars A ∘ₗ
      TensorProduct.mk A T Ω[A⁄R] 1 = KaehlerDifferential.map R B A T := by
    refine LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation R A) ?_
    intro a
    simp
  exact DFunLike.congr_fun he

variable [Algebra A C] [Algebra B C] [Algebra T C] [IsScalarTower A T C] [IsScalarTower B T C]

/-- For a pushout square `T = A ⊗[R] B` and a formally étale `T`-algebra `C`, the `C`-module
`Ω[C⁄B]` is the base change of `Ω[A⁄R]` along `A → C`. -/
@[ega "0 20.5.8" "more general",
  ega "0 20.7.6" "special case",
  ega "0 20.7.7" "special case",
  sga "7 VI 5.5" "special case"]
noncomputable def tensorKaehlerEquivOfFormallyEtalePushout [Algebra.IsPushout R B A T]
    [Algebra.FormallyEtale T C] :
    C ⊗[A] Ω[A⁄R] ≃ₗ[C] Ω[C⁄B] :=
  ((isBaseChange_map_of_isPushout R A B T).comp
    (KaehlerDifferential.isBaseChange_of_formallyEtale B T C)).equiv

/-- The equivalence `KaehlerDifferential.tensorKaehlerEquivOfFormallyEtalePushout` maps `1 ⊗ d a` to
`d` of the image of `a` in `C`. -/
theorem tensorKaehlerEquivOfFormallyEtalePushout_tmul_D [Algebra.IsPushout R B A T]
    [Algebra.FormallyEtale T C] (a : A) :
    tensorKaehlerEquivOfFormallyEtalePushout R A B T C
        ((1 : C) ⊗ₜ[A] KaehlerDifferential.D R A a) =
      KaehlerDifferential.D B C (algebraMap A C a) := by
  simp only [tensorKaehlerEquivOfFormallyEtalePushout, IsBaseChange.equiv_tmul, one_smul,
    LinearMap.comp_apply, LinearMap.restrictScalars_apply, KaehlerDifferential.map_D]
  rw [← IsScalarTower.algebraMap_apply A T C]

end KaehlerDifferential
