/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersionFinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RepresentedIdealSheaf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SchemeModule
public import SchemeTheory.Divisors.DivisorInvertibleSheaf
public import SchemeTheory.MorphismsOfSchemes.ConormalSourceTransport.Basic
public import TopicsForDerivedCategoriesInGeometry.Duality.BaseChange
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.IdealSheaf
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.IdealSheafResults
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.IsoTransport

/-!
# The ideal sheaf of the diagonal of a morphism of schemes

Let `f : Y ⟶ X` be a proper morphism of algebraic spaces that is represented by a morphism of
schemes `T ⟶ Z`. The ideal sheaf of the diagonal of `f`, as a complex on `Y ×_X Y`, is the inverse
image of the ideal sheaf of the diagonal of schemes.

## Main results

* `DCAG.Examples.Elliptic.nonempty_pull_kernel_structureMap_iso`: the ideal sheaf of a
  closed immersion of algebraic spaces commutes with flat inverse images.
* `DCAG.Examples.Elliptic.nonempty_schemeModule_diagonal_iso`: the comparison for the
  diagonal.

## References

* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 08IR](https://stacks.math.columbia.edu/tag/08IR)

## Tags

ideal sheaf, diagonal, algebraic space
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
  RingedSpaceModuleAdjunction

namespace DCAG.Examples.Elliptic

open DCAG.IntegralTransform.Elliptic

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **The ideal sheaf of a closed immersion commutes with flat inverse images**: in a cartesian
square `g' ≫ f = f' ≫ g` of algebraic spaces with `f` a closed immersion and `g` flat, `Lg^*𝓘_f`
is `𝓘_{f'}`. From the base change of the cone of `𝒪 ⟶ Rf_*𝒪` (Stacks, Tag 08IR). -/
theorem nonempty_pull_kernel_structureMap_iso {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y}
    {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : IsPullback g' f' f g)
    (hf : Space.IsClosedImmersion B S hS f.hom) (hg : IsFlatHom g) :
    Nonempty
      ((pull g).obj ((DerivedCategory.singleFunctor _ 0).obj
        (kernel (IntegralTransform.Elliptic.structureMap f))) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        (kernel (IntegralTransform.Elliptic.structureMap f'))) := by
  have hf' : Space.IsClosedImmersion B S hS f'.hom :=
    (Space.isClosedImmersion_isStableUnderBaseChange B S hS).of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS sq) hf
  obtain ⟨e⟩ := nonempty_shift_structureCone_iso f hf
  obtain ⟨e'⟩ := nonempty_shift_structureCone_iso f' hf'
  obtain ⟨κ⟩ := nonempty_pull_structureCone_iso sq
    (isQuasiCompact_of_isClosedImmersion B S hS f.hom X.2 Y.2 hf)
    (isQuasiSeparated_of_isClosedImmersion B S hS hf) (Duality.torIndependent_of_isFlat f hg)
  exact ⟨(pull g).mapIso e.symm ≪≫ ((pull g).commShiftIso (-1 : ℤ)).app (structureCone f) ≪≫
    (shiftFunctor _ (-1 : ℤ)).mapIso κ ≪≫ e'⟩

/-- The two readings of the ideal sheaf of a morphism of algebraic spaces, as the kernel of the
structure map with values in either model of the direct image, agree. -/
def kernelUnitStructureMapIso {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    kernel (RingedToposHom.unitStructureMap (smallEtaleRingedToposHom B S hS f)) ≅
      kernel (IntegralTransform.Elliptic.structureMap f) :=
  kernel.mapIso _ _ (Iso.refl _) ((pushforwardModulesIsoModulePushforward B S hS f).app
    (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS X)))
    ((IntegralTransform.Elliptic.structureMap_eq f).symm.trans (Category.id_comp _).symm)

/-- **The ideal sheaf of the diagonal of a proper morphism represented by a morphism of schemes**:
for `f` represented by `q : T ⟶ Z`, `c : Y ×_X Y ≅ W` with `W` in the site, `w : W ≅ V` an
isomorphism of schemes and `d : T ⟶ V` the diagonal, the inverse image on `Y ×_X Y` of the ideal
sheaf of `d` is `𝓘_{Δ_f}`. -/
theorem nonempty_schemeModule_diagonal_iso {T Z W : BigFppfOver B S hS} (q : T ⟶ Z)
    (hq : IsProperHom (schemeSpaceMap q))
    (c : pullback (schemeSpaceMap q) (schemeSpaceMap q) ≅ schemeSpace W) {V : Scheme.{u}}
    (w : (BigFppfOver.toScheme B S hS).obj W ≅ V) (δ : T ⟶ W)
    (hδ : pullback.diagonal (schemeSpaceMap q) ≫ c.hom = schemeSpaceMap δ)
    (d : (BigFppfOver.toScheme B S hS).obj T ⟶ V) [AlgebraicGeometry.IsClosedImmersion d]
    (hd : (BigFppfOver.toScheme B S hS).map δ ≫ w.hom = d) :
    Nonempty (schemeModule c.hom w.hom (DCAG.Divisors.negativeTwist' d.ker) ≅
      idealSheaf (schemeSpaceMap q)) := by
  have hi : AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map δ) := by
    rw [← Iso.eq_comp_inv] at hd
    rw [hd]
    infer_instance
  have sq : IsPullback (𝟙 _) (pullback.diagonal (schemeSpaceMap q)) (schemeSpaceMap δ) c.hom :=
    IsPullback.of_horiz_isIso ⟨by rw [hδ, Category.id_comp]⟩
  have sq' : IsPullback (𝟙 _) (schemeSpaceMap δ) (pullback.diagonal (schemeSpaceMap q)) c.inv :=
    IsPullback.of_horiz_isIso ⟨by rw [← hδ, Category.assoc, c.hom_inv_id, Category.comp_id,
      Category.id_comp]⟩
  have hδc : Space.IsClosedImmersion B S hS (schemeSpaceMap δ).hom :=
    (Space.isClosedImmersion_isStableUnderBaseChange B S hS).of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS sq') (isClosedImmersion_diagonal _ hq)
  obtain ⟨κ⟩ := nonempty_pull_kernel_structureMap_iso sq hδc (Openness.isFlatHom_of_iso c)
  let e := DCAG.Conormal.AffineCotangent.SourceTransport.idealSheafIsoPullbackOfSquare
    ((BigFppfOver.toScheme B S hS).map δ) (asIso d.toImage) d.imageι w
    (by rw [hd, asIso_hom, Scheme.Hom.toImage_imageι])
  rw [schemeModule_eq]
  exact ⟨(pull c.hom).mapIso (representedModuleSingleMapIso W e.symm ≪≫
    eqToIso (representedModuleSingle_eq W _) ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      (representedAssociatedModuleIdealSheafIsoKernel δ hi ≪≫
        kernelUnitStructureMapIso (schemeSpaceMap δ))) ≪≫ κ⟩

end DCAG.Examples.Elliptic
