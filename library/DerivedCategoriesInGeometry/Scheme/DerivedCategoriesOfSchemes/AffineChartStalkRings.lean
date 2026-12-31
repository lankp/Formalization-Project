/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/AffineChartStalkRings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTildeStalk

/-!
# The local rings of an affine scheme

For a commutative ring `A` and a point `y` of `Spec A`, the map `A ⟶ 𝒪_{Spec A, y}` is the
localization of `A` at the prime of `y`.  It is flat and natural in `A`, and `𝒪_{Spec A, y} ⊗_A M`
is the localization of the module `M`.

## Main results

* `AlgebraicGeometry.isLocalization_atPrime_specGermRingHom`: the local ring is a localization.
* `AlgebraicGeometry.isLocalizedModule_tensorProduct_mk_specGermRingHom`: the statement for
  modules.
* `AlgebraicGeometry.specGermRingHom_stalkMap`: naturality in the ring.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-! ### Localization -/

section Localization

variable (A : CommRingCat.{u}) (y : PrimeSpectrum (A : Type u))

/-- The map `A ⟶ 𝒪_{Spec A, y}` is the localization of `A` at the prime of `y`. -/
theorem isLocalization_atPrime_specGermRingHom :
    letI := (specGermRingHom A y).toAlgebra
    IsLocalization.AtPrime (ToType ((Spec A).presheaf.stalk y)) y.asIdeal :=
  StructureSheaf.IsLocalization.to_stalk (R := (A : Type u)) y

/-- The map `A ⟶ 𝒪_{Spec A, y}` is flat. -/
theorem flat_specGermRingHom : RingHom.Flat (specGermRingHom A y) := by
  let := (specGermRingHom A y).toAlgebra
  have := isLocalization_atPrime_specGermRingHom A y
  exact RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat (ToType ((Spec A).presheaf.stalk y)) y.asIdeal.primeCompl)

variable {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- The map `M ⟶ 𝒪_{Spec A, y} ⊗_A M` is the localization of `M` at the prime of `y`. -/
theorem isLocalizedModule_tensorProduct_mk_specGermRingHom :
    letI := (specGermRingHom A y).toAlgebra
    IsLocalizedModule y.asIdeal.primeCompl
      (TensorProduct.mk (A : Type u) (ToType ((Spec A).presheaf.stalk y)) M 1) := by
  let := (specGermRingHom A y).toAlgebra
  have := isLocalization_atPrime_specGermRingHom A y
  infer_instance

end Localization

/-! ### Naturality -/

/-- Let `φ : B ⟶ C` be a ring map and `z` a point of `Spec C` with image `y`.  The maps `B ⟶
𝒪_{Spec B, y} ⟶ 𝒪_{Spec C, z}` and `B ⟶ C ⟶ 𝒪_{Spec C, z}` are equal. -/
theorem specGermRingHom_stalkMap {B C : CommRingCat.{u}} (φ : B ⟶ C) (z : Spec C) :
    ((Spec.map φ).stalkMap z).hom.comp (specGermRingHom B (Spec.map φ z)) =
      (specGermRingHom C z).comp φ.hom :=
  congrArg CommRingCat.Hom.hom (stalkMap_toStalk φ z)

end AlgebraicGeometry

end
