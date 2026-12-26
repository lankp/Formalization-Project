/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank

This file is not part of AxiomMath/Stacks (https://github.com/AxiomMath/Stacks); it was added to this
copy of commit f56a316 in 2026.  results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import StacksFrontier.Homology.KFlat.AcyclicModule
public import StacksFrontier.Homology.KFlat.BifunctorLocalization
public import StacksFrontier.Homology.KFlat.Resolution

/-!
# K-flat resolutions of complexes of modules, for the tensor bifunctor

Let `R` be a commutative ring. Every complex of `R`-modules receives a quasi-isomorphism from a
K-flat complex (Stacks 06Y4), and a K-flat complex of modules is K-flat in either variable of the
tensor product. In the form of the localizer morphisms of
`CochainComplex.KFlatBifunctor`, these resolutions make `D(R)` the localization of the
complexes which are K-flat in one or the other variable of the tensor product, at the
quasi-isomorphisms, so that the derived bifunctor
`CochainComplex.KFlatBifunctor.derivedBifunctor` of the curried tensor product is defined.

## Main results

* `CochainComplex.DerivedTensor.OneSided.exists_kFlat_quasiIso` and
  `CochainComplex.DerivedTensor.OneSided.exists_kFlatLeft_quasiIso`: every complex of `R`-modules
  receives a quasi-isomorphism from a complex which is K-flat in the second, respectively the
  first, variable of the tensor product.
* `CochainComplex.DerivedTensor.OneSided.moduleKFlatLocalizer_hasLeftResolutions` and
  `moduleKFlatLocalizerLeft_hasLeftResolutions`: the same resolutions, as instances.

## References

* [Stacks Project, Tag 06Y4](https://stacks.math.columbia.edu/tag/06Y4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace CochainComplex.DerivedTensor.OneSided

variable (R : Type u) [CommRing R]

/-- **Stacks 06Y4, for the tensor bifunctor.**  Every complex of `R`-modules receives a
quasi-isomorphism from a complex which is K-flat in the second variable of the tensor
product. -/
theorem exists_kFlat_quasiIso (G : CochainComplex (ModuleCat.{u} R) ℤ) :
    ∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (f : P ⟶ G),
      KFlatBifunctor.KFlat (curriedTensor (ModuleCat.{u} R)) P ∧ QuasiIso f := by
  obtain ⟨P, f, hP, -, hf, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u, u} G
  exact ⟨P, f, hP, hf⟩

/-- **Stacks 06Y4, for the first variable of the tensor bifunctor.**  Every complex of
`R`-modules receives a quasi-isomorphism from a complex which is K-flat in the first variable
of the tensor product. -/
theorem exists_kFlatLeft_quasiIso (G : CochainComplex (ModuleCat.{u} R) ℤ) :
    ∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (f : P ⟶ G),
      KFlatBifunctor.KFlatLeft (curriedTensor (ModuleCat.{u} R)) P ∧ QuasiIso f := by
  obtain ⟨P, f, hP, hf⟩ := exists_kFlat_quasiIso R G
  exact ⟨P, f, CochainComplex.KFlat.kFlatLeft_of_kFlat.{u, u} hP, hf⟩

/-- **The K-flat resolutions of Stacks 06Y4, as an instance**: `exists_kFlat_quasiIso` in the
form the localization instance
`CochainComplex.KFlatBifunctor.kFlatQ_isLocalization_of_hasLeftResolutions` takes, so that
`D(R)` is the localization of the complexes of `R`-modules which are K-flat in the second
variable of the tensor product, at the quasi-isomorphisms. -/
instance moduleKFlatLocalizer_hasLeftResolutions :
    (KFlatBifunctor.kFlatLocalizer (curriedTensor (ModuleCat.{u} R))).HasLeftResolutions :=
  KFlatBifunctor.kFlatLocalizer_hasLeftResolutions _ (exists_kFlat_quasiIso R)

/-- **The left K-flat resolutions of Stacks 06Y4, as an instance**: `exists_kFlatLeft_quasiIso`
in the form the localization instance
`CochainComplex.KFlatBifunctor.kFlatQLeft_isLocalization_of_hasLeftResolutions` takes, so that
`D(R)` is the localization of the complexes of `R`-modules which are K-flat in the first
variable of the tensor product, at the quasi-isomorphisms. -/
instance moduleKFlatLocalizerLeft_hasLeftResolutions :
    (KFlatBifunctor.kFlatLocalizerLeft (curriedTensor (ModuleCat.{u} R))).HasLeftResolutions :=
  KFlatBifunctor.kFlatLocalizerLeft_hasLeftResolutions _ (exists_kFlatLeft_quasiIso R)

end CochainComplex.DerivedTensor.OneSided
