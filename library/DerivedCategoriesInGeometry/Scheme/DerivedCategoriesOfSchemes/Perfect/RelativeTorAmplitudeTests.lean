/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.InverseImageTorAmplitudeStalk
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectDerivedSections
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.FlatTorIndependent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectPerfectObjectsCanonical
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizingComplex
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackMap
public import Preliminaries.CohomologyOfSheaves.DerivedTensor.TorFlatness
public import Preliminaries.CohomologyOfSheaves.DerivedPullbackAlongOpenImmersion
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorComparisonLeft
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.StalkProjectionFormula
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeAtPoint
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectJacobsonAffineStalk
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import SchemeTheory.Schemes.Modules.SkyscraperStalk

/-!
# Relative Tor amplitude tested on modules of the base

Let `f : Y ⟶ X` be a morphism of schemes and `E ∈ D(𝒪_Y)`.  The following are equivalent, for
integers `a` and `b`: the cohomology of `E ⊗^L Lf^*M` vanishes outside `[a, b]` for every
`𝒪_X`-module `M`; for every `y ∈ Y` the stalk `E_y` has Tor amplitude in `[a, b]` over
`𝒪_{X, f(y)}`; for every `y ∈ Y` the stalk `E_y` is isomorphic in `D(𝒪_{X, f(y)})` to a complex of
flat modules which vanishes outside `[a, b]`; `E` has Tor amplitude in `[a, b]` as an object of
`D(f⁻¹𝒪_X)`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.tensorPullbackSingle`: the object `E ⊗^L Lf^*M`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.forall_isZero_homology_tensorPullbackSingle_iff`: the first two
  conditions are equivalent.
* `AlgebraicGeometry.Scheme.Hom.forall_isZero_homology_tensorPullbackSingle_iff_hasTorAmplitude`:
  the first and the last are equivalent.
* `AlgebraicGeometry.Scheme.Hom.`
  `forall_isZero_homology_tensorPullbackSingle_iff_hasFlatRepresentative` and
  `AlgebraicGeometry.Scheme.Hom.hasTorAmplitude_derivedScalarRestriction_iff_hasFlatRepresentative`:
  the first and the last are each equivalent to the third.

## Implementation notes

The stalk of `E ⊗^L Lf^*M` at `y`, read over `𝒪_{X, f(y)}`, is `E_y ⊗^L M_{f(y)}` (AxiomMath's
`AlgebraicGeometry.Scheme.Hom.stalkDerivedTensorDerivedPullbackIso`), and every module over
`𝒪_{X, f(y)}` is the stalk of a skyscraper
(`DCAG.ModuleSkyscraper.modulesStalkSkyModulesIso`).

## References

* [Stacks Project, Tag 0654](https://stacks.math.columbia.edu/tag/0654)
* [Stacks Project, Tag 08CG](https://stacks.math.columbia.edu/tag/08CG)
* [Stacks Project, Tag 09U9](https://stacks.math.columbia.edu/tag/09U9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DCAG.TorAmplitude StrictlyPerfect

universe u

namespace AlgebraicGeometry.Scheme

attribute [local instance 10000] HasDerivedCategory.standard

namespace Modules

variable {X : Scheme.{u}}

/-- The derived stalk at `x` of an `𝒪_X`-module `M` placed in degree `0` is the stalk `M_x` placed
in degree `0`. -/
def singleStalkIso (M : X.Modules) (x : X) :
    (ModuleCat.restrictScalars.{u}
        (SemilinearStalk.commStalkRingEquiv X.presheaf x).symm.toRingHom).mapDerivedCategory.obj
      ((AlgebraicGeometry.SheafOfModules.stalkFunctor
        (structureSheafOfRings.{u} X.toRingedSpace) x).mapDerivedCategory.obj
          ((DerivedCategory.singleFunctor (OXMod.{u, u} X.toRingedSpace) 0).obj M)) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        ((DCAG.ModuleSkyscraper.modulesStalkFunctor X x).obj M) :=
  (ModuleCat.restrictScalars.{u}
      (SemilinearStalk.commStalkRingEquiv X.presheaf x).symm.toRingHom).mapDerivedCategory.mapIso
        (((AlgebraicGeometry.SheafOfModules.stalkFunctor
          (structureSheafOfRings.{u} X.toRingedSpace) x).mapDerivedCategorySingleFunctor
            0).app M) ≪≫
    ((ModuleCat.restrictScalars.{u} (SemilinearStalk.commStalkRingEquiv
      X.presheaf x).symm.toRingHom).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      ((AffineRelativeTorAmplitude.modulesStalkRestrictScalarsFunctorIso X x).app M)

end Modules

namespace Hom

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- The derived stalk `E_y`, for `f : Y ⟶ X`, `E ∈ D(𝒪_Y)` and `y ∈ Y`, read over the local ring
`𝒪_{X, f(y)}`.  An abbreviation, so that the lemmas on the functors it is composed of apply. -/
abbrev relativeDerivedStalk (E : DerivedCategory (OXMod.{u, u} Y.toRingedSpace)) (y : Y) :
    DerivedCategory (ModuleCat.{u} (ToType (X.presheaf.stalk (f.base y)))) :=
  (ModuleCat.restrictScalars.{u} (stalkMapRingCat f y)).mapDerivedCategory.obj
    ((AlgebraicGeometry.SheafOfModules.stalkFunctor
      (structureSheafOfRings.{u} Y.toRingedSpace) y).mapDerivedCategory.obj E)

/-- The object `E ⊗^L Lf^*M` of `D(𝒪_Y)`, for `f : Y ⟶ X`, `E ∈ D(𝒪_Y)` and an `𝒪_X`-module `M`
placed in degree `0`.  An abbreviation, so that the lemmas on the functors it is composed of
apply. -/
abbrev tensorPullbackSingle (E : DerivedCategory (OXMod.{u, u} Y.toRingedSpace))
    (M : X.Modules) : DerivedCategory (OXMod.{u, u} Y.toRingedSpace) :=
  ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.toRingedSpace.sheaf).obj E).obj
    ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f.toLRSHom.toShHom).obj
      ((DerivedCategory.singleFunctor (OXMod.{u, u} X.toRingedSpace) 0).obj M))

/-- The cohomology sheaf `H^i(E ⊗^L Lf^*M)` is zero if and only if
`H^i(E_y ⊗^L_{𝒪_{X, f(y)}} M_{f(y)})` is zero for every `y ∈ Y`: vanishing is tested on stalks, and
the stalk at `y` is given by `AlgebraicGeometry.Scheme.Hom.stalkDerivedTensorDerivedPullbackIso`. -/
theorem isZero_homology_tensorPullbackSingle_iff
    (E : DerivedCategory (OXMod.{u, u} Y.toRingedSpace)) (M : X.Modules) (i : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor (OXMod.{u, u} Y.toRingedSpace) i).obj
        (tensorPullbackSingle f E M)) ↔
      ∀ y : Y, IsZero ((DerivedCategory.homologyFunctor _ i).obj
        (((CochainComplex.DerivedTensor.canonicalDerivedTensorProduct
          (ToType (X.presheaf.stalk (f.base y)))).tensor.obj (relativeDerivedStalk f E y)).obj
            ((DerivedCategory.singleFunctor _ 0).obj
              ((DCAG.ModuleSkyscraper.modulesStalkFunctor X (f.base y)).obj M)))) := by
  refine (AlgebraicGeometry.SheafOfModules.isZero_homologyFunctor_obj_iff_forall_stalk
    (structureSheafOfRings.{u} Y.toRingedSpace) (tensorPullbackSingle f E M) i).trans
    (forall_congr' fun y ↦ ?_)
  let e := stalkDerivedTensorDerivedPullbackIso f y
      (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct Y.toRingedSpace.sheaf) E
      ((DerivedCategory.singleFunctor (OXMod.{u, u} X.toRingedSpace) 0).obj M) ≪≫
    ((CochainComplex.DerivedTensor.canonicalDerivedTensorProduct
          (ToType (X.presheaf.stalk (f.base y)))).tensor.obj (relativeDerivedStalk f E y)).mapIso
      (Modules.singleStalkIso M (f.base y))
  exact (DCAG.DerivedCategoryHomology.isZero_homology_mapDerivedCategory_iff
    (ModuleCat.restrictScalars.{u} (stalkMapRingCat f y)) _ i).symm.trans
      ((DerivedCategory.homologyFunctor _ i).mapIso e).isZero_iff

/-- For a morphism of schemes `f : Y ⟶ X` and `E ∈ D(𝒪_Y)`, the cohomology of `E ⊗^L Lf^*M` vanishes
outside `[a, b]` for every `𝒪_X`-module `M` if and only if, for every `y ∈ Y`, the stalk `E_y` has
Tor amplitude in `[a, b]` over `𝒪_{X, f(y)}`: every module over `𝒪_{X, f(y)}` is the stalk of an
`𝒪_X`-module, a skyscraper. -/
theorem forall_isZero_homology_tensorPullbackSingle_iff
    (E : DerivedCategory (OXMod.{u, u} Y.toRingedSpace)) (a b : ℤ) :
    (∀ (M : X.Modules), ∀ i ∉ Set.Icc a b,
      IsZero ((DerivedCategory.homologyFunctor (OXMod.{u, u} Y.toRingedSpace) i).obj
        (tensorPullbackSingle f E M))) ↔
      ∀ y : Y, HasTorAmplitudeAtPoint f E y a b := by
  simp only [isZero_homology_tensorPullbackSingle_iff]
  refine ⟨fun h y ↦ ?_, fun h M i hi y ↦ ?_⟩
  · refine (hasTorAmplitudeCanonical_derivedStalk_iff_structureSheafOfRings f y E a b).2 ?_
    refine (hasTorAmplitudeIn_canonicalDerivedTensorProduct_iff _ _ a b).1 fun N i hi ↦ ?_
    refine (h ((DCAG.ModuleSkyscraper.skyModulesFunctor X (f.base y)).obj N) i hi y).of_iso ?_
    exact ((DerivedCategory.singleFunctor _ 0 ⋙
      (CochainComplex.DerivedTensor.canonicalDerivedTensorProduct
          (ToType (X.presheaf.stalk (f.base y)))).tensor.obj (relativeDerivedStalk f E y) ⋙
      DerivedCategory.homologyFunctor _ i).mapIso
        (DCAG.ModuleSkyscraper.modulesStalkSkyModulesIso X (f.base y) N)).symm
  · exact (hasTorAmplitudeIn_canonicalDerivedTensorProduct_iff _ _ a b).2
      ((hasTorAmplitudeCanonical_derivedStalk_iff_structureSheafOfRings f y E a b).1 (h y)) _ i hi

/-- For a morphism of schemes `f : Y ⟶ X` and `E ∈ D(𝒪_Y)`, the cohomology of `E ⊗^L Lf^*M` vanishes
outside `[a, b]` for every `𝒪_X`-module `M` if and only if, for every `y ∈ Y`, the stalk `E_y` is
isomorphic in `D(𝒪_{X, f(y)})` to a complex of flat `𝒪_{X, f(y)}`-modules which vanishes outside
`[a, b]` (Stacks 0654). -/
theorem forall_isZero_homology_tensorPullbackSingle_iff_hasFlatRepresentative
    (E : DerivedCategory (OXMod.{u, u} Y.toRingedSpace)) (a b : ℤ) :
    (∀ (M : X.Modules), ∀ i ∉ Set.Icc a b,
      IsZero ((DerivedCategory.homologyFunctor (OXMod.{u, u} Y.toRingedSpace) i).obj
        (tensorPullbackSingle f E M))) ↔
      ∀ y : Y, HasFlatRepresentative
        ((ModuleCat.restrictScalars (f.stalkMap y).hom).mapDerivedCategory.obj
          ((DCAG.ModuleSkyscraper.modulesStalkFunctor Y y).mapDerivedCategory.obj E)) a b :=
  (forall_isZero_homology_tensorPullbackSingle_iff f E a b).trans
    (forall_congr' fun _ ↦ hasTorAmplitudeCanonical_iff_hasFlatRepresentative _ _ a b)

/-- For a morphism of schemes `f : Y ⟶ X`, an object `E ∈ D(𝒪_Y)` has Tor amplitude in `[a, b]` as
an object of `D(f⁻¹𝒪_X)` if and only if, for every `y ∈ Y`, the stalk `E_y` is isomorphic in
`D(𝒪_{X, f(y)})` to a complex of flat `𝒪_{X, f(y)}`-modules which vanishes outside `[a, b]`.  Tor
amplitude over `f⁻¹𝒪_X` is tested on stalks by Stacks 09U9 (AxiomMath's
`hasTorAmplitude_derivedScalarRestriction_iff_forall_hasTorAmplitudeAtPoint`). -/
theorem hasTorAmplitude_derivedScalarRestriction_iff_hasFlatRepresentative
    (E : DerivedCategory (OXMod.{u, u} Y.toRingedSpace)) (a b : ℤ) :
    DCAG.Cohomology.TorAmplitude.HasTorAmplitude
        (RingedSpace.inverseImage X.toRingedSpace f.base) ((derivedScalarRestriction f).obj E)
        a b ↔
      ∀ y : Y, HasFlatRepresentative
        ((ModuleCat.restrictScalars (f.stalkMap y).hom).mapDerivedCategory.obj
          ((DCAG.ModuleSkyscraper.modulesStalkFunctor Y y).mapDerivedCategory.obj E)) a b :=
  (hasTorAmplitude_derivedScalarRestriction_iff_forall_hasTorAmplitudeAtPoint f E a b).trans
    (forall_congr' fun _ ↦ hasTorAmplitudeCanonical_iff_hasFlatRepresentative _ _ a b)

/-- For a morphism of schemes `f : Y ⟶ X` and `E ∈ D(𝒪_Y)`, the cohomology of `E ⊗^L Lf^*M` vanishes
outside `[a, b]` for every `𝒪_X`-module `M` if and only if `E` has Tor amplitude in `[a, b]` as an
object of `D(f⁻¹𝒪_X)`: both mean that every stalk `E_y` is isomorphic to a complex of flat
`𝒪_{X, f(y)}`-modules which vanishes outside `[a, b]`. -/
theorem forall_isZero_homology_tensorPullbackSingle_iff_hasTorAmplitude
    (E : DerivedCategory (OXMod.{u, u} Y.toRingedSpace)) (a b : ℤ) :
    (∀ (M : X.Modules), ∀ i ∉ Set.Icc a b,
      IsZero ((DerivedCategory.homologyFunctor (OXMod.{u, u} Y.toRingedSpace) i).obj
        (tensorPullbackSingle f E M))) ↔
      DCAG.Cohomology.TorAmplitude.HasTorAmplitude
        (RingedSpace.inverseImage X.toRingedSpace f.base) ((derivedScalarRestriction f).obj E)
        a b :=
  (forall_isZero_homology_tensorPullbackSingle_iff_hasFlatRepresentative f E a b).trans
    (hasTorAmplitude_derivedScalarRestriction_iff_hasFlatRepresentative f E a b).symm

end Hom

end AlgebraicGeometry.Scheme
