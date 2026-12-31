/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/InvertibleHomologySingle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalizationTransport
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.IsDualizingComplex
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocallyShiftedSingle
public import Preliminaries.Categories.Monoidal.InvertibleObject
public import Preliminaries.MoreOnAlgebra.Essential
public import Preliminaries.MoreOnAlgebra.Module.Injective.Polynomial
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars

/-!
# Invertible objects of the derived category of a local ring

Over a local ring an object of the derived category is invertible for the derived tensor product
if and only if its cohomology is concentrated in a single degree and is free of rank one there.

## Main results

* `Dualizing.isInvertible_iff_exists_iso_single`: over a local ring the invertible objects are the
  shifts of the ring.
* `Dualizing.exists_iso_single_iff_homology`: an object is a module `N` placed in degree `n` if and
  only if its cohomology is `N` in degree `n` and zero in all others.
* `Dualizing.isInvertible_iff_homology_concentrated_free`: the criterion on the cohomology.

## Implementation notes

The monoidal structure is the one of
`DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory`.  It is introduced in each
statement and is not an instance.

## References

* [Stacks Project, Tag 0DW9](https://stacks.math.columbia.edu/tag/0DW9)
* [Stacks Project, Tag 0FNT](https://stacks.math.columbia.edu/tag/0FNT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- The ring placed in degree `n` is locally a shift of the ring. -/
private theorem isLocallyShiftedUnit_single (R : Type u) [CommRing R] (n : ℤ) :
    DerivedCategory.Invertible.IsLocallyShiftedUnit
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)) := by
  intro p hp
  have : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u}
      (algebraMap R (Localization.Away (1 : R)))) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat
      (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ (Submonoid.powers (1 : R))))
  exact ⟨1, fun h ↦ hp.ne_top ((Ideal.eq_top_iff_one p).mpr h), n,
    ⟨(totalDerivedExtensionScalarsIsoExtendScalars.{u, u, u} _).app _ ≪≫
      extendScalarsMapDerivedCategorySingleIso _ n⟩⟩

/-- An object of the derived category of a local ring is invertible if and only if it is a shift of
the ring. -/
theorem isInvertible_iff_exists_iso_single {B : Type u} [CommRing B] [IsLocalRing B]
    (M : DerivedCategory (ModuleCat.{u} B)) :
    letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory B).choose
    MonoidalCategory.IsInvertible M ↔
      ∃ n : ℤ, Nonempty (M ≅
        (DerivedCategory.singleFunctor (ModuleCat.{u} B) n).obj (ModuleCat.of B B)) := by
  let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory B).choose
  constructor
  · intro hM
    exact exists_iso_single_of_isLocallyShiftedUnit M
      ((DerivedCategory.Invertible.isInvertible_iff_locallyShiftedUnit M).1.mp hM)
  · rintro ⟨n, ⟨e⟩⟩
    exact isInvertible_of_iso e.symm
      ((DerivedCategory.Invertible.isInvertible_iff_locallyShiftedUnit _).1.mpr
        (isLocallyShiftedUnit_single B n))

/-- An object of the derived category is isomorphic to a module `N` placed in degree `n` if and
only if its cohomology in degree `n` is isomorphic to `N` and vanishes in all other degrees. -/
theorem exists_iso_single_iff_homology {R : Type u} [CommRing R]
    (M : DerivedCategory (ModuleCat.{u} R)) (N : ModuleCat.{u} R) (n : ℤ) :
    Nonempty (M ≅ (DerivedCategory.singleFunctor (ModuleCat.{u} R) n).obj N) ↔
      (∀ i : ℤ, i ≠ n → IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj M)) ∧
        Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj M ≅ N) := by
  have homology_iso : ∀ {Y}, (M ≅ (DerivedCategory.singleFunctor _ n).obj Y) →
      ((DerivedCategory.homologyFunctor _ n).obj M ≅ Y) := fun e ↦
    (DerivedCategory.homologyFunctor _ n).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ n).app _
  constructor
  · rintro ⟨e⟩
    refine ⟨fun i hi ↦ ?_, ⟨homology_iso e⟩⟩
    · refine ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapIso e).isZero_iff.mpr ?_
      rcases lt_or_gt_of_ne hi with h | h
      · exact (DerivedCategory.isGE_iff _ n).mp inferInstance i h
      · exact (DerivedCategory.isLE_iff _ n).mp inferInstance i h
  · rintro ⟨hvan, ⟨eN⟩⟩
    have : M.IsGE n := (DerivedCategory.isGE_iff M n).mpr fun i hi ↦ hvan i (by lia)
    have : M.IsLE n := (DerivedCategory.isLE_iff M n).mpr fun i hi ↦ hvan i (by lia)
    obtain ⟨Y, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE M n
    exact ⟨e ≪≫
      (DerivedCategory.singleFunctor (ModuleCat.{u} R) n).mapIso ((homology_iso e).symm ≪≫ eN)⟩

/-- An object of the derived category of a local ring is invertible if and only if its cohomology
is the ring in one degree and vanishes in all others. -/
theorem isInvertible_iff_homology_concentrated_free {B : Type u} [CommRing B]
    [IsLocalRing B] (M : DerivedCategory (ModuleCat.{u} B)) :
    letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory B).choose
    MonoidalCategory.IsInvertible M ↔
      ∃ n : ℤ,
        (∀ i : ℤ, i ≠ n →
          IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) i).obj M)) ∧
          Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) n).obj M ≅
            ModuleCat.of B B) := by
  let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory B).choose
  exact (isInvertible_iff_exists_iso_single M).trans
    (exists_congr fun n ↦ exists_iso_single_iff_homology M (ModuleCat.of B B) n)

end Dualizing
