/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Gorenstein.EtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinMorphisms.OverAField
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import SchemeTheory.Varieties.Defs.Fibre
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.FibreScheme

/-!
# The fibre scheme of a Gorenstein morphism is Gorenstein

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11, proof
of Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`): the fibre statement is applied to the
fibre of an elliptic fibration `f : Y ⟶ X` (Reminder 11.2, `rem:elliptic_fibration`), which must be
a Gorenstein curve.  For `f` proper and Gorenstein (Stacks 0E14) with Noetherian target, and a
representative `x : Spec k ⟶ X` whose fibre `Y ×_X Spec k` is a scheme `W` over `k`, the scheme
`W` is Gorenstein (Stacks 0AWW): every local ring of `W` is Gorenstein (`isGorenstein_of_fibre`).

## Implementation notes

The proof uses AxiomMath's `isGorenstein_of_isPullback` (Stacks 0E19),
`isGorensteinAt_yoneda_iff`, `schemePointRepresentative_point` and
`isGorenstein_iff_isGorenstein_of_field` (Stacks 0C04).

## References

* [GL26, Theorem 1.7 and Reminder 11.2]
* [Stacks, Tags 06G4, 0AWW, 0E14, 0E19]
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Examples.Elliptic

open DCAG.AlgebraicSpace.Elliptic

open DCAG.AlgebraicSpace

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y : AlgebraicSpaces B S hS} {f : Y ⟶ X}

/-- **The fibre scheme of a proper Gorenstein morphism is Gorenstein**: for `f : Y ⟶ X` proper and
Gorenstein with `X` Noetherian, a representative `x : Spec k ⟶ X` and an identification
`e : W ≅ Y ×_X Spec k` of the projection to `Spec k` with `π : W ⟶ Spec k`, the scheme `W` is
Gorenstein (Stacks 0AWW, 0E19). -/
theorem isGorenstein_of_fibre (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (hG : IsGorensteinHom f) (x : Representative X)
    {W : BigFppfOver B S hS} (π : W ⟶ x.siteObject B S hS X.1)
    (e : yoneda.obj W ≅ (pullback f x.hom).1)
    (he : e.hom ≫ (pullback.snd f x.hom).hom = yoneda.map π) :
    AlgebraicGeometry.IsGorenstein ((BigFppfOver.toScheme B S hS).obj W) := by
  have hlfp : IsLocallyOfFinitePresentation B S hS f.hom :=
    (isFinitePresentation_of_isFiniteType B S hS Y.2 X.2 f.hom hX.2.2 hf.2.1
      (isQuasiSeparated_of_isSeparated B S hS hf.1)).1
  -- the base change `W ⟶ Spec k` is Gorenstein (Stacks 0E19)
  have sq : IsPullback (e.hom ≫ (pullback.fst f x.hom).hom) (yoneda.map π) f.hom x.hom.hom :=
    (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f x.hom)).of_iso e.symm
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp [← he]) (by simp) (by simp)
  have hπ := isGorenstein_of_isPullback B S hS f x.hom sq hlfp hG
  -- to the morphism of schemes, and to the scheme
  have : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map π) := by
    have := isProper_of_fibre hf x π e he
    infer_instance
  have hfib : ∀ y, IsLocallyNoetherian (((BigFppfOver.toScheme B S hS).map π).fiber y) :=
    isLocallyNoetherian_fiber_of_locallyOfFiniteType _
  have hsch : ((BigFppfOver.toScheme B S hS).map π).IsGorenstein hfib := fun w ↦ by
    have h := (isGorensteinAt_yoneda_iff B S hS W _ π hfib
      (schemePointRepresentative B S hS W w)).1 (hπ _)
    rwa [schemePointRepresentative_point] at h
  exact (Scheme.Hom.isGorenstein_iff_isGorenstein_of_field x.carrier _ hfib).1 hsch

end DCAG.Examples.Elliptic
