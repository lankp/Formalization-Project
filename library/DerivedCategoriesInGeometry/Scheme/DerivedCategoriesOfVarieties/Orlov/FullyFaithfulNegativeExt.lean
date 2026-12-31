/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/Orlov/FullyFaithfulNegativeExt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDiagonalEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ComparisonAffine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedFibreBettiBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Morphisms.Support.ZeroDimensionalTestModules
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatPushforwardBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectPerfectObjectsCanonical
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectProperPushforwardBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TensorBaseChange.KFlatTensor
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.ConvolutionPerfect
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.KernelCategory
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.SingleKernel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.IntegralTransformQcoh.Convolution
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.ModuleRlimTensorLimit
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.IdealSheafResolution
public import SchemeTheory.ConstructionsOfSchemes.IdealSheafStalk
public import SchemeTheory.Divisors.Relative.SmoothSection
public import SchemeTheory.LimitsOfSchemes.ChowFiniteType.ModuleSupport
public import SchemeTheory.LimitsOfSchemes.InvertibleUnconditional
public import SchemeTheory.LimitsOfSchemes.RelativeApproximation.FlatDescent
public import SchemeTheory.MoreOnFlatness.Divisors.EtaQuasicoherent
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Affine
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.RegularImmersion
public import SchemeTheory.MorphismsOfSchemes.FiniteTypeAtLocally
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.PropertiesOfSchemes.ColimitClose.Basic
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationPullbackScheme
public import SchemeTheory.Varieties.PicardBaseChange.MulIsomorphism

/-!
# A fully faithful exact functor has no negative Ext between images of sheaves

Let `F : D_perf(𝒪_X) ⥤ D_perf(𝒪_Y)` be fully faithful and commute with the shift. For perfect
objects `A ∈ D^{≤ 0}` and `B ∈ D^{≥ 0}` every morphism `F(A)[t] ⟶ F(B)` with `t > 0` vanishes.

## Main results

* `AlgebraicGeometry.map_shift_hom_eq_zero_of_fullyFaithful`

-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Perfect.BoundedLocallyFreeComplexes (PerfectDerivedCategory)

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

/-- A fully faithful functor of perfect complexes commuting with the shift has no negative
`Ext` between images of objects in `D^{≤ 0}` and in `D^{≥ 0}`. -/
theorem map_shift_hom_eq_zero_of_fullyFaithful {X Y : Scheme.{u}}
    (F : PerfectDerivedCategory X ⥤ PerfectDerivedCategory Y) (hF : F.FullyFaithful)
    [F.Additive] [F.CommShift ℤ] (A B : PerfectDerivedCategory X) (hA : A.obj.IsLE 0)
    (hB : B.obj.IsGE 0)
    (t : ℤ) (ht : 0 < t) (u : (F.obj A)⟦t⟧ ⟶ F.obj B) : u = 0 := by
  obtain ⟨v, hv⟩ : ∃ v : A⟦t⟧ ⟶ B, F.map v = (F.commShiftIso t).hom.app A ≫ u :=
    ⟨hF.preimage _, hF.map_preimage _⟩
  have hv0 : v = 0 := by
    apply (ObjectProperty.fullyFaithfulι _).map_injective
    have : (A.obj⟦t⟧).IsLE (-t) :=
      DerivedCategory.TStructure.t.isLE_shift A.obj 0 t (-t) (by lia)
    have : ((ObjectProperty.ι _).obj (A⟦t⟧)).IsLE (-t) :=
      ⟨(DerivedCategory.TStructure.t.isLE_of_iso
        (X := A.obj⟦t⟧) (((ObjectProperty.ι _).commShiftIso t).app A).symm (-t)).le⟩
    rw [Functor.map_zero]
    exact DerivedCategory.TStructure.t.zero_of_isLE_of_isGE _ (-t) 0 (by lia) this hB
  have : (F.commShiftIso t).hom.app A ≫ u = 0 := by rw [← hv, hv0, F.map_zero]
  rwa [Preadditive.IsIso.comp_left_eq_zero] at this

end AlgebraicGeometry
